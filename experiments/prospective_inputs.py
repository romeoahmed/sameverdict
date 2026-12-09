"""Evaluator-side acquisition, feature projection and source-label release for v0.3."""

import json
import re
from collections import Counter
from collections.abc import Callable, Generator, Iterator
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import UTC, datetime
from decimal import Decimal
from hashlib import file_digest, sha256
from io import BytesIO
from math import isfinite
from pathlib import Path
from shutil import copyfileobj
from typing import IO
from urllib.request import urlopen
from zipfile import ZipFile

STATES = {"CA": "06", "TX": "48", "FL": "12", "NY": "36", "OH": "39", "WA": "53"}
FEATURES = (
    "AGEP",
    "COW",
    "SCHL",
    "MAR",
    "OCCP",
    "POBP",
    "RELP",
    "WKHP",
    "SEX",
    "RAC1P",
)
SOURCE_STATES = ("CA", "TX")
CENSUS = "https://www2.census.gov/programs-surveys/acs/data/pums/2018/1-Year/"
GAS_URL = (
    "https://archive.ics.uci.edu/static/public/224/gas+sensor+array+drift+dataset.zip"
)
type ID = tuple[str, str, int] | tuple[int, int]
type Vector = tuple[int | str | float, ...]
type Rows = dict[ID, Vector]


def compact(value: object) -> str:
    """Serialize a JSON value canonically, including SHAKE domains and hash keys."""
    return json.dumps(value, separators=(",", ":"), sort_keys=True, allow_nan=False)


def save(path: Path, value: object) -> None:
    """Write one canonical UTF-8 JSON record with its terminating LF."""
    path.write_text(compact(value) + "\n", encoding="utf8")


def digest(path: Path) -> str:
    """Hash a local artifact without interpreting its contents."""
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def key(*parts: object) -> bytes:
    """Order frozen IDs by the unsigned SHA-256 digest of their compact array."""
    return sha256(compact(parts).encode()).digest()


def acs_file(state: str) -> str:
    """Return the official state person archive name."""
    return f"csv_p{state.lower()}.zip"


def acs_member(archive: ZipFile, state: str) -> str:
    """Require exactly the official person member for the named state."""
    (member,) = [
        n
        for n in archive.namelist()
        if Path(n).name.lower() == f"psam_p{STATES[state]}.csv"
    ]
    return member


@contextmanager
def gas_members(
    path: Path,
) -> Generator[tuple[ZipFile, dict[int, str], dict[str, str]]]:
    """Open the ten period members, including a nested distribution ZIP if present."""

    def periods(archive: ZipFile) -> dict[int, str]:
        names = [
            n
            for n in archive.namelist()
            if re.fullmatch(r"batch(?:10|[1-9])\.dat", Path(n).name, re.IGNORECASE)
        ]
        found = {int(Path(n).stem[5:]): n for n in names}
        if len(names) != 10 or set(found) != set(range(1, 11)):
            raise ValueError("Expected one member per sensor period, 1 through 10.")
        return found

    with ZipFile(path) as outer:
        inner = [n for n in outer.namelist() if n.lower().endswith(".zip")]
        if not inner:
            yield outer, periods(outer), {}
        else:
            (name,) = inner
            payload = outer.read(name)
            with ZipFile(BytesIO(payload)) as nested:
                yield nested, periods(nested), {name: sha256(payload).hexdigest()}


def archive_members(path: Path, state: str | None) -> dict[str, str]:
    """Hash opaque uncompressed bytes, without interpreting any data field."""

    def checksum(stream: IO[bytes]) -> str:
        h = sha256()
        while chunk := stream.read(1 << 20):
            h.update(chunk)
        return h.hexdigest()

    if state is not None:
        with ZipFile(path) as archive:
            name = acs_member(archive, state)
            with archive.open(name) as member:
                return {name: checksum(member)}
    with gas_members(path) as (archive, periods, hashes):
        for name in periods.values():
            with archive.open(name) as member:
                hashes[name] = checksum(member)
        return hashes


def acquire(data: Path) -> None:
    """Fetch official archives once and record acquisition times and byte digests."""
    data.mkdir(parents=True, exist_ok=True)
    if any(data.iterdir()):
        raise FileExistsError("Acquisition requires an empty directory.")
    sources = [(acs_file(s), CENSUS + acs_file(s), s) for s in STATES]
    receipt = {}
    for name, url, state in [*sources, ("gas.zip", GAS_URL, None)]:
        path = data / name
        with urlopen(url, timeout=180) as response, path.open("xb") as output:
            copyfileobj(response, output)
        receipt[name] = {
            "url": url,
            "retrieved_utc": datetime.now(UTC).isoformat(timespec="seconds"),
            "release": "2018 ACS 1-year person PUMS"
            if state
            else "UCI 224 (2013 batch 10 correction)",
            "sha256": digest(path),
            "members": archive_members(path, state),
        }
        save(data / "sources.json", receipt)


@dataclass
class Cohort:
    """Feature-only selection in frozen sampling order, plus allowed training labels."""

    rows: Rows
    labels: dict[ID, int]
    counts: dict[str, int]


def projector(header: bytes, names: tuple[str, ...]) -> Callable[[bytes], list[bytes]]:
    """Frame scalar CSV records in bytes, capturing only explicitly named fields."""
    columns = [
        v.strip(b'"').decode("ascii") for v in header.rstrip(b"\r\n").split(b",")
    ]
    if len(set(columns)) != len(columns) or not set(names) <= set(columns):
        raise ValueError("Missing or repeated ACS column.")
    field = rb'(?:"(?:[^"]|"")*"|[^,"]*+)'
    pattern = re.compile(
        b",".join(b"(" + field + b")" if name in names else field for name in columns)
    )
    captured = [name for name in columns if name in names]
    groups = [1 + captured.index(name) for name in names]

    def project(line: bytes) -> list[bytes]:
        match = pattern.fullmatch(line.rstrip(b"\r\n"))
        if match is None:
            raise ValueError("Malformed ACS CSV record.")
        values = [match[g] for g in groups]
        return [
            (v[1:-1].replace(b'""', b'"') if v.startswith(b'"') else v).strip()
            for v in values
        ]

    return project


def acs_cohort(data: Path, state: str, trace: Path) -> tuple[Cohort, Counter[Vector]]:
    """Select household representatives and release only prescribed source labels."""
    seen = set()
    houses: dict[str, tuple[bytes, tuple[str, str, int], Vector]] = {}
    eligible = 0
    with ZipFile(data / acs_file(state)) as archive:
        member = acs_member(archive, state)
        with archive.open(member) as stream, trace.open("x", encoding="utf8") as log:
            header = stream.readline()
            features = projector(
                header, ("ST", "SERIALNO", "SPORDER", "PWGTP", *FEATURES)
            )
            for raw in stream:
                fips, serial, order, wt, *values_raw = features(raw)
                if int(fips) != int(STATES[state]):
                    raise ValueError(f"Unexpected state code in {state} archive.")
                house = serial.decode("ascii")
                if not house:
                    raise ValueError(f"Missing serial number in {state}.")
                ident = (state, house, int(order))
                if ident in seen:
                    raise ValueError(f"Repeated ACS ID in {state}.")
                seen.add(ident)
                values = tuple(int(v) if v else "missing" for v in values_raw)
                age, hours = values[0], values[7]
                keep = (
                    isinstance(age, int)
                    and age > 16
                    and isinstance(hours, int)
                    and hours > 0
                    and bool(wt)
                    and int(wt) >= 1
                )
                log.write(
                    compact([ident, values, int(wt) if wt else None, keep]) + "\n"
                )
                if keep:
                    eligible += 1
                    candidate = (key("knowwhen-v03", "acs2018", *ident), ident, values)
                    if house not in houses or candidate[:2] < houses[house][:2]:
                        houses[house] = candidate
        ranked = sorted(
            houses, key=lambda h: (key("knowwhen-v03-household", state, h), h)
        )
        source = state in SOURCE_STATES
        limit = 8000 if source else 1024
        rows: Rows = {houses[h][1]: houses[h][2] for h in ranked[:limit]}
        # The target path never even resolves the index of the outcome column.
        labels: dict[ID, int] = {}
        if source:
            with archive.open(member) as stream:
                header = stream.readline()
                identities = projector(header, ("SERIALNO", "SPORDER"))
                income = projector(header, ("PINCP",))
                for raw in stream:
                    serial, order = identities(raw)
                    ident = (state, serial.decode("ascii"), int(order))
                    if ident in rows:
                        (value,) = income(raw)
                        if not value:
                            raise ValueError(
                                f"Missing required source income in {state}."
                            )
                        labels[ident] = int(int(value) > 50000)
        counts = {
            "raw": len(seen),
            "eligible": eligible,
            "retained": len(houses),
            "selected": len(rows),
        }
        return Cohort(rows, labels, counts), Counter(v for _, _, v in houses.values())


def sensor_features(line: bytes) -> tuple[Decimal, ...]:
    """Discard the leading opaque token and project only indexed numeric features."""
    vector = [Decimal(0)] * 128
    used = set()
    # Locate the boundary without decoding or materializing the leading class token.
    boundary = re.match(rb"\s*\S+", line)
    if boundary is None:
        raise ValueError("Empty sensor record.")
    for token in line[boundary.end() :].split():
        index, number = token.split(b":")
        j = int(index)
        if j in used or not 1 <= j <= 128:
            raise ValueError("Repeated or out-of-range sensor feature.")
        used.add(j)
        value = Decimal(number.decode("ascii"))
        if not value.is_finite() or not isfinite(float(value)):
            raise ValueError("Nonfinite sensor feature.")
        vector[j - 1] = value
    return tuple(vector)


def gas_cohorts(data: Path, out: Path) -> Iterator[tuple[int, Cohort]]:
    """Deduplicate chronologically; release labels only on retained source IDs."""
    seen: dict[tuple[Decimal, ...], tuple[int, int]] = {}
    with gas_members(data / "gas.zip") as (archive, members, _):
        for period in range(1, 11):
            source = period <= 5
            rows: Rows = {}
            raw_count = 0
            with (
                archive.open(members[period]) as stream,
                (out / f"uci224-{period}.jsonl").open("x", encoding="utf8") as log,
            ):
                for raw_count, line in enumerate(stream, 1):
                    ident = (period, raw_count)
                    features = sensor_features(line)
                    first = seen.setdefault(features, ident)
                    log.write(compact([ident, first]) + "\n")
                    if first == ident:
                        rows[ident] = tuple(map(float, features))
            ranked = sorted(rows, key=lambda i: (key("knowwhen-v03", "uci224", *i), i))
            selected = {i: rows[i] for i in (ranked if source else ranked[:1024])}
            labels: dict[ID, int] = {}
            if source:
                with archive.open(members[period]) as stream:
                    for n, line in enumerate(stream, 1):
                        if (period, n) in selected:
                            label = int(line.split(None, 1)[0])
                            if not 1 <= label <= 6:
                                raise ValueError(
                                    f"Invalid required source class in period {period}."
                                )
                            labels[period, n] = label
            counts = {
                "raw": raw_count,
                "duplicates": raw_count - len(rows),
                "retained": len(rows),
                "selected": len(selected),
            }
            yield period, Cohort(selected, labels, counts)
