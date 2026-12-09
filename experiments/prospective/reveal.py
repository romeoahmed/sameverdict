"""Check the signed v0.3 design and decode selected outcomes in the evaluator."""

import argparse
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

from knowwhen import freeze_chow

from .artifacts import compact, digest, read, save, write_rows
from .inputs import (
    SOURCE_STATES,
    STATES,
    acs_file,
    acs_member,
    archive_members,
    gas_members,
    projector,
)
from .screen import ASYMMETRIC
from .seal import identical, schedule

RECORD = Path("docs/results")
SEAL_SHA256 = "22ee91b4ac3f0ee60e07739d7da98d1094d3db3e2bffd74d7d463795a5e87dd2"


def require(condition: bool, message: str) -> None:
    """Reject a mismatch before using the corresponding evidence."""
    if not condition:
        raise ValueError(message)


def preflight(
    data: Path, screen: Path, rebuild: Path, *, restore: bool = False
) -> tuple[dict, dict]:
    """Check acquisition, signed design, blinded rebuild and all draw domains."""
    manifest = RECORD / "v03-seal.json"
    require(digest(manifest) == SEAL_SHA256, "Published design seal mismatch.")
    seal = read(manifest)
    require(
        digest(Path("docs/protocol-v0.3.md")) == seal["protocol_sha256"],
        "Protocol digest mismatch.",
    )
    receipt = read(data / "sources.json")
    require(receipt.keys() == seal["acquisition"].keys(), "Archive inventory mismatch.")
    for state in (*STATES, None):
        name = acs_file(state) if state else "gas.zip"
        source = seal["acquisition"][name]
        require(
            all(
                receipt[name][k] == source[k]
                for k in ("url", "release", "members", "sha256")
            )
            and digest(data / name) == source["sha256"]
            and archive_members(data / name, state) == source["members"],
            f"Archive or member mismatch: {name}",
        )
    files = identical(screen, rebuild)
    require(
        len(files) == seal["identical_files"]
        and {k: v for k, v in files.items() if k.startswith(("plans/", "designs/"))}
        == seal["batch_digests"]
        and files["screen.csv"]
        == digest(RECORD / "v03-screen.csv")
        == seal["screen_sha256"],
        "Rebuilt screen or predictions differ from the design seal.",
    )
    matching, counts = schedule(screen, seal["master"])
    require(counts == seal["schedule_checks"], "Draw domains differ from the seal.")
    keydir = screen.with_name(screen.name + "-seal")
    artifacts = (
        ("files.json", files, seal["files_sha256"]),
        ("matching.json", matching, seal["random_matching_sha256"]),
    )
    for filename, value, expected in artifacts:
        encoded = (compact(value) + "\n").encode("utf8")
        require(
            sha256(encoded).hexdigest() == expected,
            f"Reconstructed seal mismatch: {filename}",
        )
    if restore:
        keydir.mkdir(exist_ok=False)
        save(keydir / "master.json", seal["master"])
        for filename, value, _ in artifacts:
            save(keydir / filename, value)
    require(read(keydir / "master.json") == seal["master"], "Master key mismatch.")
    for filename, _, expected in artifacts:
        require(
            digest(keydir / filename) == expected, f"Local seal mismatch: {filename}"
        )
    return seal, matching


def acs_labels(data: Path, state: str, ids: set[tuple]) -> dict[tuple, int]:
    """Release thresholded income only for selected IDs in one target state."""
    require(state in STATES and state not in SOURCE_STATES, "Expected a target state.")
    found = {}
    with (
        ZipFile(data / acs_file(state)) as archive,
        archive.open(acs_member(archive, state)) as stream,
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
    require(found.keys() == ids, f"Missing selected IDs in {state}.")
    return found


def sensor_labels(data: Path, period: int, ids: set[tuple]) -> dict[tuple, int]:
    """Release one registered integer class per selected line in a target period."""
    require(period in range(6, 11), "Expected a target sensor period.")
    found = {}
    with (
        gas_members(data / "gas.zip") as (archive, members, _),
        archive.open(members[period]) as stream,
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
    require(found.keys() == ids, f"Missing selected IDs in period {period}.")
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
        for policy in (old, new):
            errors.append(sum(truth[i] != p for i, p in policy.items()))
            classification = (
                sum(matrix[truth[i]][p] for i, p in policy.items())
                if matrix is not None
                else errors[-1]
            )
            totals.append(classification + price * (len(truth) - len(policy)))
        gain = totals[0] - totals[1]
        # Folded rows have the same gain for every label, including class zero.
        folded = (old.keys() | new.keys()) - {u.id for u in diff.units}
        constant = sum(
            diff.loss.at(old.get(i), 0) - diff.loss.at(new.get(i), 0) for i in folded
        )
        variable = sum((u.gain(truth[u.id], diff.loss) for u in diff.units), Fraction())
        census = constant + variable
        shifted = variable - sum(u.support[0] for u in diff.units)
        require(
            (shifted > diff.null_total) == (gain > 0),
            "Census decision disagrees with batch loss.",
        )
        require(census == gain, "Full-batch loss and individual census disagree.")
        covs = {}
        for matching in ("id", "random", "difficulty"):
            value = ""
            if equal:
                pairs = (
                    batch["matching"][f"{lhs}-{rhs}"]
                    if matching == "random"
                    else design[matching]
                )
                shared = sum(
                    (old[i] != truth[i]) - (new[i] != truth[i])
                    for i in old.keys() & new.keys()
                )
                exchange = sum(
                    (old[i] != truth[i]) - (new[j] != truth[j]) for i, j in pairs
                )
                require(
                    exchange + shared == gain,
                    "Paired census and full-batch losses disagree.",
                )
                value = (
                    str(covariance(pairs, old, new, truth)) if len(pairs) > 1 else ""
                )
            covs[matching + "_cov"] = value
        records.append(
            {k: batch[k] for k in ("dataset", "target", "block")}
            | {
                "old": lhs,
                "new": rhs,
                "loss": loss,
                "n": len(truth),
                "q_old": len(old),
                "q_new": len(new),
                "old_errors": errors[0],
                "new_errors": errors[1],
                "old_loss": totals[0],
                "new_loss": totals[1],
                "gain": gain,
                **covs,
            }
        )
    return records


def prepare(
    data: Path, screen: Path, rebuilt: Path, work: Path, *, restore: bool = False
) -> None:
    """Freeze evaluator-only inputs after all pre-reveal checks succeed."""
    seal, matching = preflight(data, screen, rebuilt, restore=restore)
    work.mkdir(mode=0o700, parents=True, exist_ok=False)
    batches = work / "batches"
    batches.mkdir()
    records = []
    for tag, domain in sorted(seal["cohorts"].items()):
        if domain["role"] != "target":
            continue
        ds, target_text = tag.split("-")
        target = target_text if ds == "acs2018" else int(target_text)
        plans = [
            read(screen / "plans" / f"{tag}-{i}.json")
            for i in range(len(domain["batches"]))
        ]
        ids = {tuple(key) for plan in plans for key in plan["ids"]}
        labels = (
            acs_labels(data, target_text, ids)
            if ds == "acs2018"
            else sensor_labels(data, int(target_text), ids)
        )
        for block, plan in enumerate(plans):
            name = f"{tag}-{block}"
            batch = {
                "dataset": ds,
                "target": target,
                "block": block,
                "master": seal["master"],
                "plan": plan,
                "truth": [labels[tuple(i)] for i in plan["ids"]],
                "matching": matching[name],
                "designs": read(screen / "designs" / (name + ".json")),
            }
            records.extend(baseline(batch))
            save(batches / (name + ".json"), batch)
    write_rows(work / "baseline.csv", records)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("data", "screen", "rebuilt", "work"):
        parser.add_argument(name, type=Path)
    parser.add_argument(
        "--restore-seal",
        action="store_true",
        help="Restore private seal files from the signed master in a fresh checkout.",
    )
    args = parser.parse_args()
    prepare(args.data, args.screen, args.rebuilt, args.work, restore=args.restore_seal)
