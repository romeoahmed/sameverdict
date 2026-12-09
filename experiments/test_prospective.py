"""Exercise the signed prospective screen on byte-poisoned synthetic archives."""

import csv
import json
import secrets
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from shutil import copytree
from zipfile import ZIP_DEFLATED, ZipFile

import pytest

from .prospective_inputs import acs_cohort, gas_cohorts
from .prospective_seal import schedule, seal

STATES = {"CA": "06", "TX": "48", "FL": "12", "NY": "36", "OH": "39", "WA": "53"}
HOUSEHOLDS = {"CA": 8001, "TX": 128, "FL": 1030, "NY": 127, "OH": 128, "WA": 520}
COLUMNS = (
    "SERIALNO,SPORDER,PWGTP,AGEP,COW,SCHL,MAR,OCCP,POBP,RELP,WKHP,SEX,RAC1P,PINCP,ST"
)


def _rank(*parts: str | int) -> bytes:
    return sha256(json.dumps(parts, separators=(",", ":")).encode()).digest()


def _households(state: str) -> list[str]:
    serials = [str(10_000_000 + i) for i in range(HOUSEHOLDS[state])]
    return sorted(serials, key=lambda s: (_rank("knowwhen-v03-household", state, s), s))


def _person(state: str, serial: str) -> int:
    return min(
        (1, 2), key=lambda p: (_rank("knowwhen-v03", "acs2018", state, serial, p), p)
    )


def _acs(data: Path, state: str, poison: bytes, fault: str) -> None:
    rows = [COLUMNS.encode()]
    serials = _households(state)
    for rank in reversed(range(len(serials))):
        serial = serials[rank]
        people = (1, 2) if rank == 0 else (1,)
        for person in people:
            chosen = len(people) == 1 or person == _person(state, serial)
            label = poison
            if state in {"CA", "TX"} and chosen and rank < 8000:
                label = b"0" if int(serial) % 10 < 5 else b"50001"
                if fault == "source-income" and state == "CA" and rank == 1:
                    label = b""
            age = 18 + int(serial) % 20
            cow = "" if age % 5 == 0 else "2"
            record = f"{serial},{person},1,{age},{cow},10,1,2000,11,0,40,2,1,".encode()
            row = record + label + b"," + STATES[state].encode()
            rows.append(row)
            if fault == "duplicate-id" and state == "CA" and rank == 1:
                rows.append(row)
    for invalid, (age, hours, weight) in enumerate(
        (("16", "20", "1"), ("30", "", "1"), ("30", "40", "0"))
    ):
        record = (
            f"9000000{invalid},1,{weight},{age},1,10,1,2000,11,0,{hours},2,1,".encode()
        )
        rows.append(record + poison + b"," + STATES[state].encode())
    with ZipFile(data / f"csv_p{state.lower()}.zip", "w", ZIP_DEFLATED) as archive:
        archive.writestr(f"psam_p{STATES[state]}.csv", b"\n".join(rows) + b"\n")


def _archives(data: Path, poison: bytes, fault: str = "") -> None:
    data.mkdir()
    for state in STATES:
        _acs(data, state, poison, fault)
    inner = BytesIO()
    with ZipFile(inner, "w", ZIP_DEFLATED) as archive:
        for period in range(1, 11):
            n = {7: 127, 8: 1031}.get(period, 128)
            rows = []
            for j in range(n):
                label = str(1 + j % 6).encode() if period < 6 else poison
                features = f"1:{period * 1000 + j} 128:{j % 6}".encode()
                if fault == "repeated-index" and period == 1 and j == 0:
                    features += b" 128:1"
                rows.append(label + b" " + features)
            if period in {2, 6}:
                # Same numeric vector as (1, 1), with an explicit decimal zero.
                rows.append(poison + b" 1:1e3 64:-0.00")
            archive.writestr(f"Dataset/batch{period}.dat", b"\n".join(rows) + b"\n")
    with ZipFile(data / "gas.zip", "w", ZIP_DEFLATED) as archive:
        archive.writestr("Dataset.zip", inner.getvalue())


def _files(root: Path) -> dict[Path, bytes]:
    return {p.relative_to(root): p.read_bytes() for p in root.rglob("*") if p.is_file()}


def test_only_features_reach_the_screen(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """An exact repeat and a change in every hidden token yield identical plans."""
    for variable in (
        "OMP_NUM_THREADS",
        "OPENBLAS_NUM_THREADS",
        "VECLIB_MAXIMUM_THREADS",
    ):
        monkeypatch.setenv(variable, "1")
    pytest.importorskip("sklearn")
    from .prospective import screen

    original, altered = tmp_path / "data", tmp_path / "altered"
    _archives(original, b"\xffUNREADABLE")
    _archives(altered, b"\xfeUNRELATED")
    first, repeat, hidden = (tmp_path / name for name in ("first", "repeat", "hidden"))
    screen(original, first)
    screen(original, repeat)
    screen(altered, hidden)
    snapshot = _files(first)
    assert _files(repeat) == snapshot
    assert _files(hidden) == snapshot

    sizes = {
        "FL": [512, 512],
        "OH": [128],
        "WA": [512],
        "6": [128],
        "8": [512, 512],
        "9": [128],
        "10": [128],
    }
    with (first / "screen.csv").open(newline="") as table:
        cells = list(csv.DictReader(table))
    assert {(row["target"], int(row["block"]), int(row["n"])) for row in cells} == {
        (target, block, n)
        for target, blocks in sizes.items()
        for block, n in enumerate(blocks)
    }
    for target, blocks in sizes.items():
        is_income = target in STATES
        for block, n in enumerate(blocks):
            batch = [
                row
                for row in cells
                if (row["target"], int(row["block"])) == (target, block)
            ]
            assert len(batch) == (10 if is_income else 6)
            for row in batch:
                (reverse,) = (
                    other
                    for other in batch
                    if (other["old"], other["new"], other["loss"])
                    == (row["new"], row["old"], row["loss"])
                )
                assert (reverse["O"], reverse["I"], reverse["S"], reverse["N"]) == (
                    row["I"],
                    row["O"],
                    row["S"],
                    row["N"],
                )
                assert int(row["q_old"]) == n * int(row["old"][2:]) // 100
                n_changed = int(row["N"])
                shared, outgoing, incoming = (int(row[h]) for h in ("S", "O", "I"))
                assert n_changed == shared + outgoing + incoming
                assert int(row["diag8"]) == (
                    row["loss"] == "0-1" and 8 < n_changed <= 24
                )
                for budget in (32, 64, 128):
                    if n_changed == 0:
                        expected = "identical"
                    elif n_changed <= budget:
                        expected = "affordable"
                    elif row["q_old"] == row["q_new"] and min(shared, outgoing) == 0:
                        expected = "one-stratum"
                    else:
                        expected = "primary"
                    assert row[f"B{budget}"] == expected
                if row["old"] == "RF65" and row["new"] == "RF85":
                    step = n * 85 // 100 - n * 65 // 100
                    assert (shared, outgoing, incoming, n_changed) == (0, 0, step, step)
                    if row["loss"] == "0-1":
                        assert int(row["two_point"]) == 1
            if is_income:
                ordered = _households(target)
                ids = [
                    (target, s, _person(target, s) if s == ordered[0] else 1)
                    for s in ordered[512 * block : 512 * block + n]
                ]
                dataset = "acs2018"
            else:
                period = int(target)
                total = 1031 if period == 8 else 128
                retained = sorted(
                    range(1, total + 1),
                    key=lambda line: (
                        _rank("knowwhen-v03", "uci224", period, line),
                        line,
                    ),
                )
                ids = [
                    (period, line) for line in retained[512 * block : 512 * block + n]
                ]
                dataset = "uci224"
            plan = json.loads(
                (first / "plans" / f"{dataset}-{target}-{block}.json").read_bytes()
            )
            assert plan["ids"] == [list(i) for i in sorted(ids)]


@pytest.mark.parametrize(
    ("fault", "error"),
    [
        ("duplicate-id", "Repeated ACS ID"),
        ("source-income", "Missing required source income"),
        ("repeated-index", "Repeated or out-of-range sensor feature"),
    ],
)
def test_input_failure_stops_projection(tmp_path: Path, fault: str, error: str) -> None:
    """Malformed feature inputs and missing selected source outcomes fail closed."""
    data = tmp_path / "data"
    _archives(data, b"\xffUNREADABLE", fault)
    with pytest.raises(ValueError, match=error):
        if fault == "repeated-index":
            list(gas_cohorts(data, tmp_path))
        else:
            acs_cohort(data, "CA", tmp_path / "trace")


def test_matching_inverse_and_pre_key_integrity(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Both directions share a bijection. A changed byte blocks key issuance."""
    first, second = tmp_path / "screen", tmp_path / "repeat"
    (first / "plans").mkdir(parents=True)
    accepted = {"LR80": [0, 1, 2, 3, 4, 5], "RF80": [0, 6, 7, 8, 9, 10]}
    plan = Path("plans/uci224-6-0.json")
    (first / plan).write_text(json.dumps({"accepted": accepted}))
    (first / "screen.csv").write_text(
        "dataset,target,block,old,new,N,S,O,I,diag8\n"
        "uci224,6,0,LR80,RF80,11,1,5,5,1\n"
        "uci224,6,0,RF80,LR80,11,1,5,5,1\n"
    )
    matching, counts = schedule(first, "0" * 64)
    # The frozen SHAKE domain has rank 66 in 5!, yielding [2, 3, 0, 4, 1].
    forward = [(1, 8), (2, 9), (3, 6), (4, 10), (5, 7)]
    assert matching["uci224-6-0"]["LR80-RF80"] == forward
    assert matching["uci224-6-0"]["RF80-LR80"] == sorted((j, i) for i, j in forward)
    assert counts == {
        "match_domains": 1,
        "draw_domains": 1024,
        "paired_decodes": 512,
        "stratum_domains": 3072,
    }

    copytree(first, second)
    altered = second / plan
    altered.write_bytes(altered.read_bytes().replace(b"10", b"11", 1))
    monkeypatch.setattr(
        secrets, "token_hex", lambda n: pytest.fail("Premature master key.")
    )
    with pytest.raises(ValueError, match="screens disagree"):
        seal(first, second, tmp_path / "results", {})
