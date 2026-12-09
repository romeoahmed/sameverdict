"""Run the v0.3 feature screen. No target-label reader is part of this experiment."""

import argparse
import csv
import json
import os
import warnings
from collections import Counter
from fractions import Fraction
from importlib.metadata import version
from itertools import combinations
from pathlib import Path
from typing import Any

from knowwhen import freeze, freeze_chow

from .prospective_inputs import (
    FEATURES,
    ID,
    SOURCE_STATES,
    STATES,
    Cohort,
    Vector,
    acquire,
    acs_cohort,
    digest,
    gas_cohorts,
    save,
)

BUDGETS = (32, 64, 128)
PAIRS = (("LR80", "RF80"), ("LR65", "RF85"), ("RF65", "RF85"))
ASYMMETRIC = ((0, Fraction(1, 3)), (1, 0))
THREADS = ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS")
type Record = dict[str, Any]


def fit(dataset: str, sources: list[Cohort]):
    """Fit the source-only transformation and both registered classifiers."""
    import numpy as np
    from sklearn.compose import ColumnTransformer
    from sklearn.ensemble import RandomForestClassifier
    from sklearn.linear_model import LogisticRegression
    from sklearn.preprocessing import OneHotEncoder, StandardScaler

    acs = dataset == "acs2018"
    rows = [features for source in sources for features in source.rows.values()]
    labels = [source.labels[i] for source in sources for i in source.rows]
    # Give all categories the same representation, including the missing category.
    transform = (
        ColumnTransformer(
            [
                ("continuous", StandardScaler(), [0, 7]),
                (
                    "categorical",
                    OneHotEncoder(handle_unknown="ignore"),
                    [1, 2, 3, 4, 5, 6, 8, 9],
                ),
            ]
        )
        if acs
        else StandardScaler()
    )
    models = {
        "LR": LogisticRegression(C=1, solver="lbfgs", max_iter=2000),
        "RF": RandomForestClassifier(
            n_estimators=128,
            min_samples_leaf=5,
            max_features="sqrt",
            random_state=17,
            n_jobs=1,
        ),
    }
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        x = transform.fit_transform(np.asarray(rows, dtype=str if acs else float))
        for name, model in models.items():
            try:
                model.fit(x, labels)
            except (ValueError, Warning) as error:
                raise RuntimeError(f"{dataset} {name} fit failed: {error}") from error
    info = {
        "sklearn_version": version("scikit-learn"),
        "classes": list(map(int, models["LR"].classes_)),
        "models": {k: m.get_params() for k, m in models.items()},
        "iterations_lr": models["LR"].n_iter_.tolist(),
        "fit_warnings": 0,
        "features": list(FEATURES) if acs else list(range(1, 129)),
        "transformation": (
            "standardize AGEP/WKHP; one-hot lexical string codes; ignore unknown"
            if acs
            else "standardize all columns"
        ),
        "training_rows": len(rows),
    }
    return transform, models, info


def diag_counts(sizes: tuple[int, int, int]) -> list[int]:
    """Implement the supplementary eight-label allocation using exact ratio ties."""
    counts = [int(n > 0) for n in sizes]
    for _ in range(8 - sum(counts)):
        h = max(
            (i for i, n in enumerate(sizes) if counts[i] < n),
            key=lambda i: Fraction(sizes[i], counts[i] + 1),
        )
        counts[h] += 1
    return counts


def candidates(
    dataset: str,
    target: str | int,
    block: int,
    n: int,
    policies: dict[str, dict[int, int]],
    scores: dict[str, dict[int, float]],
) -> tuple[list[Record], list[Record]]:
    """Freeze directional supports and every eligibility cell."""
    summaries, designs = [], []
    for lhs, rhs in PAIRS:
        equal = lhs == "LR80"
        for old, new in ((lhs, rhs), (rhs, lhs)):
            a, b = policies[old], policies[new]
            binary = dataset == "acs2018"
            losses = ("0-1", "income") if binary and not equal else ("0-1",)
            for loss in losses:
                diff = freeze_chow(
                    a,
                    b,
                    binary=binary,
                    reject_cost=Fraction(1, 2) if equal else Fraction(1, 4),
                    loss=ASYMMETRIC if loss == "income" else None,
                )
                sizes = (
                    sum(u.old is not None and u.new is not None for u in diff.units),
                    len(a.keys() - b.keys()),
                    len(b.keys() - a.keys()),
                )
                diagnostic = loss == "0-1" and 8 < len(diff) <= 24
                row = {
                    "dataset": dataset,
                    "target": target,
                    "block": block,
                    "old": old,
                    "new": new,
                    "loss": loss,
                    "n": n,
                    "q_old": len(a),
                    "q_new": len(b),
                    "S": sizes[0],
                    "O": sizes[1],
                    "I": sizes[2],
                    "N": len(diff),
                    "null_cap": str(diff.null_total),
                    "two_point": int(diff.endpoints_only),
                }
                for budget in BUDGETS:
                    if not len(diff):
                        status = "identical"
                    elif len(diff) <= budget:
                        status = "affordable"
                    elif equal and not all(sizes):
                        status = "one-stratum"
                    else:
                        status = "primary"
                    row[f"B{budget}"] = status
                row["diag8"] = int(diagnostic)
                design = {
                    "old": old,
                    "new": new,
                    "loss": loss,
                    "cap": str(diff.null_total),
                    "two_point": diff.endpoints_only,
                    "units": [
                        [u.id, str(u.width), [str(v - u.support[0]) for v in u.support]]
                        for u in diff.units
                    ],
                    "diag_counts": diag_counts(sizes) if diagnostic else None,
                }
                if equal:
                    for matching, by in (
                        ("id", None),
                        ("difficulty", (scores[old[:2]], scores[new[:2]])),
                    ):
                        paired = freeze(a, b, binary=binary, match_by=by)
                        design[matching] = [[u.old_id, u.new_id] for u in paired.pairs]
                summaries.append(row)
                designs.append(design)
    return summaries, designs


def screen_batch(
    out: Path,
    dataset: str,
    target: str | int,
    block: int,
    cohort: Cohort,
    ids: list[ID],
    transform,
    models: dict,
) -> tuple[list[Record], dict]:
    """Rank source-fitted predictions and freeze every candidate on one batch."""
    import numpy as np

    ids = sorted(ids)
    x = transform.transform(
        np.asarray(
            [cohort.rows[i] for i in ids], dtype=str if dataset == "acs2018" else float
        )
    )
    n = len(ids)
    policies, predictions, ties, difficulties = {}, {}, {}, {}
    for name, model in models.items():
        probabilities = model.predict_proba(x)
        classes = model.classes_[np.argmax(probabilities, axis=1)].tolist()
        confidence = probabilities.max(axis=1).tolist()
        max_ties = (probabilities == probabilities.max(axis=1, keepdims=True)).sum(
            axis=1
        )
        predictions[name] = {"class": classes, "score": confidence}
        ties[name] = {"max_class_ties": int(np.count_nonzero(max_ties > 1))}
        difficulties[name] = {i: 1 - p for i, p in enumerate(confidence)}
        order = sorted(range(n), key=lambda i: (-confidence[i], i))
        for pct in (65, 80) if name == "LR" else (65, 80, 85):
            q = n * pct // 100
            chosen = sorted(order[:q])
            policies[f"{name}{pct}"] = {i: classes[i] for i in chosen}
            cutoff = confidence[order[q - 1]]
            ties[name][str(pct)] = {
                "score": cutoff,
                "at_cutoff": confidence.count(cutoff),
                "accepted_at_cutoff": sum(confidence[i] == cutoff for i in chosen),
            }
    tag = f"{dataset}-{target}-{block}.json"
    save(
        out / "plans" / tag,
        {
            "ids": ids,
            "predictions": predictions,
            "accepted": {k: list(v) for k, v in policies.items()},
        },
    )
    summaries, designs = candidates(dataset, target, block, n, policies, difficulties)
    save(out / "designs" / tag, designs)
    return summaries, ties


def overlaps(counts: dict[str, Counter[Vector]]) -> list[Record]:
    """Count distinct common covariates and cross-state person pairs, before pooling."""
    result = []
    for a, b in combinations(counts, 2):
        common = counts[a].keys() & counts[b].keys()
        result.append(
            {
                "states": [a, b],
                "vectors": len(common),
                "person_pairs": sum(counts[a][v] * counts[b][v] for v in common),
            }
        )
    return result


def screen(data: Path, output: Path) -> None:
    """Build one complete deterministic feature-only trace in a fresh directory."""
    for name in THREADS:
        if os.environ.get(name) != "1":
            raise ValueError(f"Set {name}=1 before starting Python.")
    output.mkdir(parents=True, exist_ok=False)
    for name in ("traces", "plans", "designs", "selections"):
        (output / name).mkdir()
    domains: Record = {}
    fits, ties, summary = {}, {}, []
    retained, selected = {}, {}
    for dataset in ("acs2018", "uci224"):
        cohorts: dict[str | int, Cohort] = {}
        if dataset == "acs2018":
            for state in STATES:
                cohort, retained[state] = acs_cohort(
                    data, state, output / "traces" / f"{dataset}-{state}.jsonl"
                )
                cohorts[state] = cohort
                selected[state] = Counter(cohort.rows.values())
        else:
            cohorts.update(gas_cohorts(data, output / "traces"))
        sources = [
            c for t, c in cohorts.items() if t in (*SOURCE_STATES, 1, 2, 3, 4, 5)
        ]
        transform, models, fits[dataset] = fit(dataset, sources)
        for target, cohort in cohorts.items():
            source = target in (*SOURCE_STATES, 1, 2, 3, 4, 5)
            ids = list(cohort.rows)
            tag = f"{dataset}-{target}"
            save(output / "selections" / f"{tag}.json", ids)
            blocks = (
                [] if source else [ids[i : i + 512] for i in range(0, len(ids), 512)]
            )
            short = len(blocks.pop()) if blocks and len(blocks[-1]) < 128 else 0
            domains[tag] = dict(
                cohort.counts,
                role="source" if source else "target",
                batches=[len(b) for b in blocks],
                short_remainder=short,
            )
            for number, batch in enumerate(blocks):
                rows, ties[f"{tag}-{number}"] = screen_batch(
                    output, dataset, target, number, cohort, batch, transform, models
                )
                summary.extend(rows)
    save(output / "domains.json", domains)
    save(output / "fit.json", fits)
    save(output / "ties.json", ties)
    save(
        output / "overlap.json",
        {
            "household_representatives": overlaps(retained),
            "selected": overlaps(selected),
        },
    )
    with (output / "screen.csv").open("x", newline="", encoding="utf8") as stream:
        fields = (
            "dataset",
            "target",
            "block",
            "old",
            "new",
            "loss",
            "n",
            "q_old",
            "q_new",
            "S",
            "O",
            "I",
            "N",
            "null_cap",
            "two_point",
            *(f"B{b}" for b in BUDGETS),
            "diag8",
        )
        writer = csv.DictWriter(stream, fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(summary)


def main() -> None:
    """Acquire, screen twice in fresh directories, then seal the matching and draws."""
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    for name in ("acquire", "screen", "seal"):
        cmd = actions.add_parser(name)
        cmd.add_argument("data", type=Path)
        if name != "acquire":
            cmd.add_argument("output", type=Path)
        if name == "seal":
            cmd.add_argument("repeat", type=Path)
            cmd.add_argument("results", type=Path)
    args = parser.parse_args()
    if args.action == "acquire":
        acquire(args.data)
        return
    receipt = json.loads((args.data / "sources.json").read_bytes())
    expected = {"csv_p" + s.lower() + ".zip" for s in STATES} | {"gas.zip"}
    if set(receipt) != expected or any(
        digest(args.data / n) != receipt[n]["sha256"] for n in expected
    ):
        raise ValueError("Incomplete or mismatched acquisition receipt.")
    if args.action == "screen":
        screen(args.data, args.output)
    else:
        from .prospective_seal import seal

        seal(args.output, args.repeat, args.results, receipt)


if __name__ == "__main__":
    main()
