"""Check the signed v0.3 design and decode selected outcomes in the evaluator."""

import json
from fractions import Fraction
from hashlib import sha256
from itertools import groupby
from math import factorial
from operator import itemgetter
from pathlib import Path
from zipfile import ZipFile

from knowwhen import derive_rank, freeze_chow
from knowwhen.sampling import permutation

from .artifacts import (
    PUBLISHED,
    Candidate,
    Record,
    compact,
    digest,
    read,
    read_rows,
    save,
    write_rows,
)
from .inputs import (
    SOURCE_STATES,
    STATES,
    acs_file,
    acs_member,
    gas_member,
    projector,
)
from .screen import ASYMMETRIC


def random_matching(
    accepted: dict[str, list[int]],
    dataset: str,
    target: str | int,
    block: int,
    master: str,
) -> dict[str, list[tuple[int, int]]]:
    """Draw the registered bijection once and invert it for the reverse switch."""
    lr, rf = set(accepted["LR80"]), set(accepted["RF80"])
    outgoing, incoming = sorted(lr - rf), sorted(rf - lr)
    size = len(outgoing)
    domain = compact(["match", dataset, target, block, "LR80-RF80", size])
    order = permutation(size, derive_rank(master, domain, factorial(size)))
    pairs = [(i, incoming[j]) for i, j in zip(outgoing, order, strict=True)]
    return {"LR80-RF80": pairs, "RF80-LR80": sorted((j, i) for i, j in pairs)}


def verified_batches(data: Path, screen: Path) -> list[dict]:
    """Check the external inputs and the reconstructed design before label release."""
    manifest = read(PUBLISHED / "v03-inputs.json")
    for name, source in manifest["archives"].items():
        if digest(data / name) != source["sha256"]:
            raise ValueError(f"Archive differs from the published input: {name}")
    eligibility = PUBLISHED / "v03-screen.csv"
    if (screen / "screen.csv").read_bytes() != eligibility.read_bytes():
        raise ValueError("Eligibility differs from the published screen.")

    keys = {
        (r["dataset"], r["target"], int(r["block"])) for r in read_rows(eligibility)
    }
    batches, matching, fingerprints = [], {}, {}
    for dataset, domain, block in sorted(keys):
        name = f"{dataset}-{domain}-{block}"
        target = domain if dataset == "acs2018" else int(domain)
        batch: Record = {
            "dataset": dataset,
            "target": target,
            "block": block,
            "master": manifest["master"],
        }
        for directory, field in (("plans", "plan"), ("designs", "designs")):
            path = f"{directory}/{name}.json"
            payload = (screen / path).read_bytes()
            fingerprints[path] = sha256(payload).hexdigest()
            batch[field] = json.loads(payload)
        matching[name] = random_matching(
            batch["plan"]["accepted"], dataset, target, block, manifest["master"]
        )
        batch["matching"] = matching[name]
        batches.append(batch)
    fingerprints["matching.json"] = sha256(
        (compact(matching) + "\n").encode()
    ).hexdigest()
    if sha256(compact(fingerprints).encode()).hexdigest() != manifest["design_sha256"]:
        raise ValueError(
            "Rebuilt plans, designs or random matchings differ from registration."
        )
    return batches


def acs_labels(data: Path, state: str, ids: set[tuple]) -> dict[tuple, int]:
    """Release thresholded income only for selected IDs in one target state."""
    if state not in STATES or state in SOURCE_STATES:
        raise ValueError(f"Expected a target state, got {state}.")
    found = {}
    with (
        ZipFile(data / acs_file(state)) as archive,
        archive.open(acs_member(state)) as stream,
    ):
        header = stream.readline()
        identity = projector(header, ("SERIALNO", "SPORDER"))
        income = projector(header, ("PINCP",))
        for row in stream:
            serial, order = identity(row)
            key = (state, serial.decode("ascii"), int(order))
            if key in ids:
                (value,) = income(row)
                if not value or key in found:
                    raise ValueError(
                        f"Missing income or repeated selected ID in {state}."
                    )
                found[key] = int(int(value) > 50_000)
    if found.keys() != ids:
        raise ValueError(f"Missing selected IDs in {state}.")
    return found


def sensor_labels(data: Path, period: int, ids: set[tuple]) -> dict[tuple, int]:
    """Release one registered integer class per selected line in a target period."""
    if period not in range(6, 11):
        raise ValueError(f"Expected a target sensor period, got {period}.")
    found = {}
    with (
        ZipFile(data / "gas.zip") as archive,
        archive.open(gas_member(period)) as stream,
    ):
        for i, line in enumerate(stream, 1):
            key = (period, i)
            if key in ids:
                parts = line.split(None, 1)
                if not parts or parts[0] not in (b"1", b"2", b"3", b"4", b"5", b"6"):
                    raise ValueError(
                        f"Missing or invalid selected class in period {period}."
                    )
                found[key] = int(parts[0])
    if found.keys() != ids:
        raise ValueError(f"Missing selected IDs in period {period}.")
    return found


def covariance(
    pairs: list, old: dict[int, int], new: dict[int, int], truth: list[int]
) -> Fraction:
    """Compute the finite-population sampling covariance with denominator r-1."""
    n = len(pairs)
    if n < 2:
        raise ValueError("Sample covariance requires at least two pairs.")
    x = [int(old[i] != truth[i]) for i, _ in pairs]
    y = [int(new[j] != truth[j]) for _, j in pairs]
    return (
        sum(a * b for a, b in zip(x, y, strict=True)) - Fraction(sum(x) * sum(y), n)
    ) / (n - 1)


def baseline(batch: dict) -> list[dict]:
    """Evaluate whole policies directly and compare every difference census."""
    plan, truth = batch["plan"], batch["truth"]
    n = len(truth)
    records = []
    for design in batch["designs"]:
        lhs, rhs, loss = (design[k] for k in ("old", "new", "loss"))
        old, new = (
            {
                i: plan["predictions"][name[:2]]["class"][i]
                for i in plan["accepted"][name]
            }
            for name in (lhs, rhs)
        )
        equal = lhs.endswith("80")
        price = Fraction(1, 2 if equal else 4)
        matrix = ASYMMETRIC if loss == "income" else None
        diff = freeze_chow(
            old,
            new,
            binary=batch["dataset"] == "acs2018",
            reject_cost=price,
            loss=matrix,
        )
        totals, errors = [], []
        margins = {}
        for role, policy in (("old", old), ("new", new)):
            errors.append(sum(truth[i] != p for i, p in policy.items()))
            classification = (
                sum(matrix[truth[i]][p] for i, p in policy.items())
                if matrix is not None
                else errors[-1]
            )
            q = len(policy)
            totals.append(classification + price * (n - q))
            margins[role + "_coverage"] = Fraction(q, n)
            margins[role + "_error_rate"] = Fraction(errors[-1], q) if q else ""
            margins[role + "_mean_loss"] = totals[-1] / n
        gain = totals[0] - totals[1]
        # The cap is rounded down to the attainable lattice. Compare the exact
        # gain using all row floors, and compare the decision using the frozen cap.
        constant_ids = (old.keys() | new.keys()) - {u.id for u in diff.units}
        constant = sum(
            diff.loss.at(old.get(i), 0) - diff.loss.at(new.get(i), 0)
            for i in constant_ids
        )
        variable = sum((u.gain(truth[u.id], diff.loss) for u in diff.units), Fraction())
        shifted = variable - sum(u.support[0] for u in diff.units)
        if constant + variable != gain or (shifted > diff.null_total) != (gain > 0):
            raise ValueError("Difference census disagrees with whole-batch loss.")
        covs = dict.fromkeys(("id_cov", "random_cov", "difficulty_cov"), "")
        if equal:
            shared = sum(
                (old[i] != truth[i]) - (new[i] != truth[i])
                for i in old.keys() & new.keys()
            )
            for name, pairs in (
                ("id_cov", design["id"]),
                ("random_cov", batch["matching"][f"{lhs}-{rhs}"]),
                ("difficulty_cov", design["difficulty"]),
            ):
                exchange = sum(
                    (old[i] != truth[i]) - (new[j] != truth[j]) for i, j in pairs
                )
                if shared + exchange != gain:
                    raise ValueError("Paired census disagrees with whole-batch loss.")
                if len(pairs) > 1:
                    covs[name] = str(covariance(pairs, old, new, truth))
        records.append(
            {k: batch[k] for k in ("dataset", "target", "block")}
            | {
                "old": lhs,
                "new": rhs,
                "loss": loss,
                "n": n,
                "q_old": len(old),
                "q_new": len(new),
                "old_errors": errors[0],
                "new_errors": errors[1],
                "old_loss": totals[0],
                "new_loss": totals[1],
                "gain": gain,
                **covs,
                **margins,
                "mean_gain": gain / n,
            }
        )
    return records


def prepare(data: Path, screen: Path, work: Path) -> None:
    """Freeze evaluator-only inputs after all pre-reveal checks succeed."""
    batches = verified_batches(data, screen)
    work.mkdir(mode=0o700, parents=True, exist_ok=False)
    (work / "batches").mkdir()
    records = []
    for (dataset, target), group in groupby(
        batches, key=itemgetter("dataset", "target")
    ):
        domain = list(group)
        ids = {tuple(key) for batch in domain for key in batch["plan"]["ids"]}
        labels = (
            acs_labels(data, target, ids)
            if dataset == "acs2018"
            else sensor_labels(data, target, ids)
        )
        for batch in domain:
            batch["truth"] = [labels[tuple(i)] for i in batch["plan"]["ids"]]
            records.extend(baseline(batch))
            save(work / "batches" / f"{dataset}-{target}-{batch['block']}.json", batch)
    write_rows(work / "baseline.csv", sorted(records, key=Candidate.parse))
