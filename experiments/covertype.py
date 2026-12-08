"""Freeze geographic candidates without target outcomes, then audit a sealed plan."""

import argparse
import csv
import gzip
import json
from collections import defaultdict
from collections.abc import Iterator, Mapping, Sequence
from fractions import Fraction
from hashlib import file_digest, sha256
from math import factorial
from pathlib import Path
from typing import TypedDict

from knowwhen.diff import Diff, freeze
from knowwhen.replay import verify, verify_design
from knowwhen.sampling import draw_seed, rank_hex, read_rank

type Plans = dict[str, dict[str, list[tuple[int, int]]]]


class Comparison(TypedDict):
    """One policy switch and budget on a geographic batch."""

    batch: str
    update: str
    budget: int
    role: str
    old_errors: int
    new_errors: int
    delta: int


class Decision(Comparison):
    """One method decision on that comparison."""

    method: str
    rep: int
    adopt: int
    labels: int
    net: int
    missed: int
    reason: str


ARCHIVE_SHA256 = "614360d0257557dd1792834a85a1cdebfadc3c4f30b011d56afee7ffb5b15771"
BUDGETS = (64, 128, 256, 512)
LEVEL = Fraction(1, 20)
UPDATES = (("LR", "HG"), ("HG", "LR"), ("MLP", "HG"), ("HG", "MLP"), ("LR", "LOCAL"))
AUDITS = (
    ("scheduled", None),
    ("terminal", None),
    ("fixed", None),
    ("joint", "variance"),
    ("directional", "variance"),
    ("directional", "information"),
)


def _labels(archive: Path, authorized: set[int]) -> dict[int, int]:
    """Decode the outcome field only for explicitly requested original row IDs."""
    with gzip.open(archive, "rb") as source:
        labels = {
            i: int(line.rsplit(b",", 1)[1])
            for i, line in enumerate(source)
            if i in authorized
        }
    if labels.keys() != authorized:
        raise ValueError("Some requested source rows are missing.")
    return labels


def write_rows(path: Path, rows: Sequence[Mapping[str, object]]) -> None:
    """Write study rows in the first row's column order to a fresh CSV."""
    with path.open("x", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def _policies(archive: Path) -> tuple[Plans, int]:
    try:
        import numpy as np
        from sklearn.ensemble import HistGradientBoostingClassifier
        from sklearn.linear_model import LogisticRegression
        from sklearn.neighbors import KNeighborsRegressor
        from sklearn.neural_network import MLPClassifier
        from sklearn.pipeline import make_pipeline
        from sklearn.preprocessing import StandardScaler
    except ImportError as exc:
        raise RuntimeError(
            "Install the experiments dependency group for screening."
        ) from exc

    x = np.loadtxt(archive, delimiter=",", dtype=np.int16, usecols=range(54))
    indicators = x[:, 10:14]
    if x.shape != (581012, 54) or not (
        np.isin(indicators, (0, 1)).all() and (indicators.sum(axis=1) == 1).all()
    ):
        raise ValueError("Unexpected Covertype features or wilderness indicators.")
    _, first = np.unique(x, axis=0, return_index=True)
    first.sort()
    areas = x[:, 10:14].argmax(axis=1) + 1
    ids = {
        area: np.random.default_rng(1208 + area).permutation(
            first[areas[first] == area]
        )
        for area in range(1, 5)
    }
    train = np.concatenate([ids[a][:8000] for a in (1, 3)])
    ref = np.concatenate([ids[a][8000:9000] for a in (1, 3)])
    tests = {
        f"A{a}-{j + 1}": ids[a][768 * j : 768 * (j + 1)]
        for a in (2, 4)
        for j in range(2)
    }
    if len(train) != 16000 or len(ref) != 2000:
        raise ValueError("Insufficient source rows for the registered split.")
    if any(len(rows) != 768 for rows in tests.values()):
        raise ValueError("A target batch has fewer than the registered 768 rows.")
    source = _labels(archive, set(map(int, np.concatenate([train, ref]))))
    y = [source[int(i)] for i in train]
    x = np.delete(x, np.s_[10:14], axis=1)
    models = {
        "LR": make_pipeline(StandardScaler(), LogisticRegression(max_iter=1000)),
        "HG": HistGradientBoostingClassifier(
            max_iter=60, early_stopping=False, random_state=17
        ),
        "MLP": make_pipeline(
            StandardScaler(),
            MLPClassifier(
                hidden_layer_sizes=(32,),
                max_iter=400,
                early_stopping=True,
                random_state=17,
            ),
        ),
    }
    for model in models.values():
        model.fit(x[train], y)
    correct = np.equal(models["LR"].predict(x[ref]), [source[int(i)] for i in ref])
    local = make_pipeline(StandardScaler(), KNeighborsRegressor(n_neighbors=32))
    local.fit(x[ref, :10], correct.astype(float))

    plans = {}
    for batch, rows in tests.items():
        maps = {}
        for name, model in models.items():
            probabilities = model.predict_proba(x[rows])
            classes = model.classes_[probabilities.argmax(axis=1)]
            maximum = probabilities.max(axis=1)
            scores = {name: maximum}
            if name == "LR":
                scores["LOCAL"] = (maximum + local.predict(x[rows, :10])) / 2
            for policy, score in scores.items():
                accepted = np.lexsort((rows, -score))[: len(rows) * 4 // 5]
                maps[policy] = sorted((int(rows[i]), int(classes[i])) for i in accepted)
        plans[batch] = maps
    return plans, len(first)


def policy_changes(
    plans: Plans,
) -> Iterator[tuple[str, str, dict[int, int], dict[int, int], Diff]]:
    """Yield every registered directional comparison in batch order."""
    for batch, maps in plans.items():
        for baseline, candidate in UPDATES:
            old, new = dict(maps[baseline]), dict(maps[candidate])
            yield batch, f"{baseline}-{candidate}", old, new, freeze(old, new)


def screening_role(s: int, r: int, budget: int) -> str:
    """Classify eligibility using stratum sizes and budget alone."""
    if not s or not r:
        return "one-stratum" if s or r else "identical"
    return "mixed-census" if s + 2 * r <= budget else "primary"


def _sealed_ranks(plans: Plans, digest: str, sealed: Path) -> dict[str, list[str]]:
    manifest = json.loads(sealed.read_text())
    if manifest["plan_sha256"] != digest:
        raise ValueError("Accepted maps differ from the frozen screen.")
    ranks = manifest["ranks"]
    for batch, update, _, _, diff in policy_changes(plans):
        key = f"{batch}/{update}"
        values = ranks.get(key, ())
        limit = factorial(len(diff.singles) + len(diff.pairs))
        if len(values) != 3 or any(read_rank(v) >= limit for v in values):
            raise ValueError(f"Invalid frozen ranks for {key}.")
    return ranks


def screen(archive: Path, out: Path, ranks: Path | None) -> None:
    """Publish frozen maps, label-free eligibility, and exact hexadecimal ranks."""
    check_archive(archive)
    plans, unique = _policies(archive)
    encoded = json.dumps(plans, separators=(",", ":")).encode()
    digest = sha256(encoded).hexdigest()
    prior = _sealed_ranks(plans, digest, ranks) if ranks is not None else None
    seeds, rows = {}, []
    for batch, update, old, _, diff in policy_changes(plans):
        s, r = len(diff.singles), len(diff.pairs)
        case = f"{batch}/{update}"
        seeds[case] = (
            prior[case]
            if prior is not None
            else [rank_hex(draw_seed(diff)) for _ in range(3)]
        )
        rows.append(
            dict(
                batch=batch,
                update=update,
                n=768,
                q=len(old),
                s=s,
                r=r,
                census=s + 2 * r,
                **{f"B{b}": screening_role(s, r, b) for b in BUDGETS},
            )
        )
    out.mkdir(parents=True)
    (out / "maps.json").write_bytes(encoded)
    (out / "ranks.json").write_text(
        json.dumps({"plan_sha256": digest, "ranks": seeds}, indent=2) + "\n"
    )
    write_rows(out / "screen.csv", rows)
    print(f"Unique rows {unique}, proposals {len(rows)}, map SHA-256 {digest}.")


def accepted_errors(policy: Mapping[int, int], truth: Mapping[int, int]) -> int:
    """Count errors on a policy's accepted IDs during outcome evaluation."""
    return sum(y != truth[i] for i, y in policy.items())


def _decision(
    base: Comparison, method: str, rep: int, approved: bool, cost: int, reason: str
) -> Decision:
    gain = base["delta"]
    return {
        **base,
        "method": method,
        "rep": rep,
        "adopt": int(approved),
        "labels": cost,
        "net": gain if approved else 0,
        "missed": 0 if approved else max(0, gain),
        "reason": reason,
    }


def field_inputs(
    archive: Path, plan: Path, sealed: Path
) -> tuple[Plans, dict[str, list[str]], dict[int, int]]:
    """Authenticate the archive, accepted maps and rank bounds before reveal."""
    frozen = (plan / "maps.json").read_bytes()
    plans = json.loads(frozen)
    ranks = _sealed_ranks(plans, sha256(frozen).hexdigest(), sealed)
    check_archive(archive)
    authorized = {
        i for maps in plans.values() for entries in maps.values() for i, _ in entries
    }
    return plans, ranks, _labels(archive, authorized)


def evaluate(archive: Path, plan: Path, sealed: Path, out: Path) -> None:
    """Evaluate every registered cell with isolated purchases and replay."""
    from knowwhen.isolated import AuditWorker

    plans, all_ranks, truth = field_inputs(archive, plan, sealed)
    rows = []
    stratum_sizes = {}
    out.mkdir(parents=True)
    with (out / "purchases.jsonl").open("x") as purchases:
        for batch, update, old, new, diff in policy_changes(plans):
            verify_design(diff, old, new)
            errors = accepted_errors(old, truth), accepted_errors(new, truth)
            gain = errors[0] - errors[1]
            if gain != sum(
                u.gain(tuple(truth[i] for i in u.ids))
                for u in (*diff.singles, *diff.pairs)
            ):
                raise ValueError(
                    "Oracle change differs from the policy-error identity."
                )
            s, r = len(diff.singles), len(diff.pairs)
            stratum_sizes[batch, update] = s
            ranks = all_ranks[f"{batch}/{update}"]
            with AuditWorker(diff, truth) as worker:
                for budget in BUDGETS:
                    base: Comparison = {
                        "batch": batch,
                        "update": update,
                        "budget": budget,
                        "role": screening_role(s, r, budget),
                        "old_errors": errors[0],
                        "new_errors": errors[1],
                        "delta": gain,
                    }

                    rows.append(_decision(base, "retain", 0, False, 0, "unconditional"))
                    rows.append(_decision(base, "switch", 0, True, 0, "unconditional"))
                    for rep, rank in enumerate(ranks, 1):
                        for method, allocation in AUDITS:
                            seed = read_rank(rank)
                            result = worker.run(
                                budget,
                                seed=seed,
                                alpha=LEVEL,
                                method=method,
                                allocation=allocation,
                            )
                            verify(
                                diff,
                                result,
                                truth=truth,
                                budget=budget,
                                seed=seed,
                                alpha=LEVEL,
                                method=method,
                                allocation=allocation,
                            )
                            label = (
                                method
                                if method != "directional"
                                else f"directional-{allocation}"
                            )
                            rows.append(
                                _decision(
                                    base,
                                    label,
                                    rep,
                                    result.approved,
                                    result.cost,
                                    result.reason,
                                )
                            )
                            transcript = [
                                (e.stratum, e.index, e.labels) for e in result.events
                            ]
                            purchases.write(
                                json.dumps(
                                    [batch, update, budget, label, rep, transcript]
                                )
                                + "\n"
                            )
            print(f"Replayed {batch} {update}", flush=True)
    write_rows(out / "decisions.csv", rows)
    write_rows(out / "summary.csv", summary(rows, stratum_sizes))


def summary(
    rows: Sequence[Decision], stratum_sizes: Mapping[tuple[str, str], int]
) -> list[dict[str, int | str]]:
    """Pool realized trials by sign, budget and acquisition regime."""
    totals = defaultdict(lambda: [0] * 5)
    for row in rows:
        budget = row["budget"]
        regime = row["role"]
        if regime == "primary":
            regime = (
                "s>B" if stratum_sizes[row["batch"], row["update"]] > budget else "s<=B"
            )
        sign = "positive" if row["delta"] > 0 else "nonpositive"
        metrics = totals[budget, regime, sign, row["method"]]
        for j, value in enumerate(
            (1, row["adopt"], row["labels"], row["net"], row["missed"])
        ):
            metrics[j] += value
    columns = (
        "budget",
        "regime",
        "gain",
        "method",
        "trials",
        "adopted",
        "labels",
        "net",
        "missed",
    )
    return [
        dict(zip(columns, (*key, *counts), strict=True))
        for key, counts in sorted(totals.items())
    ]


def check_archive(archive: Path) -> None:
    """Validate the complete registered Covertype archive."""
    with archive.open("rb") as f:
        if file_digest(f, "sha256").hexdigest() != ARCHIVE_SHA256:
            raise ValueError("Unexpected Covertype archive checksum.")


def main(args: Sequence[str] | None = None) -> None:
    """Run one stage in a fresh output directory."""
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="stage", required=True)
    prepare = commands.add_parser("screen", help="freeze models and audit ranks")
    audit = commands.add_parser("evaluate", help="audit frozen models")
    for command in (prepare, audit):
        command.add_argument(
            "--archive", type=Path, default=Path("data/covtype.data.gz")
        )
        command.add_argument("--out", type=Path, required=True)
        command.add_argument("--ranks", type=Path, required=command is audit)
    audit.add_argument("--plan", type=Path, required=True)
    ns = parser.parse_args(args)
    if ns.out.exists():
        parser.error("Choose a fresh output directory.")
    if ns.stage == "screen":
        screen(ns.archive, ns.out, ns.ranks)
    else:
        evaluate(ns.archive, ns.plan, ns.ranks, ns.out)


if __name__ == "__main__":
    main()
