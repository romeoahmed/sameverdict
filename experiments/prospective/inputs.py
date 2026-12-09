"""Evaluator-side acquisition, feature projection and source-label release for v0.3."""

import re
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from decimal import Decimal
from hashlib import sha256
from math import isfinite
from pathlib import Path
from shutil import copyfileobj
from urllib.request import urlopen
from zipfile import ZipFile

from .artifacts import PUBLISHED, compact, read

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
type ID = tuple[str, str, int] | tuple[int, int]
type Vector = tuple[int | str | float, ...]
type Rows = dict[ID, Vector]


def key(*parts: object) -> bytes:
    """Order frozen IDs by the unsigned SHA-256 digest of their compact array."""
    return sha256(compact(parts).encode()).digest()


def acs_file(state: str) -> str:
    """Return the official state person archive name."""
    return f"csv_p{state.lower()}.zip"


def acs_member(state: str) -> str:
    """Name the state person file in the registered ACS release."""
    return f"psam_p{STATES[state]}.csv"


def gas_member(period: int) -> str:
    """Name the measurement file in the registered sensor release."""
    return f"Dataset/batch{period}.dat"


def acquire(data: Path) -> None:
    """Download the published study inputs to a fresh directory."""
    data.mkdir(parents=True, exist_ok=False)
    for name, source in read(PUBLISHED / "v03-inputs.json")["archives"].items():
        with (
            urlopen(source["url"], timeout=180) as response,
            (data / name).open("xb") as output,
        ):
            copyfileobj(response, output)


@dataclass
class Cohort:
    """Feature-only selection in frozen sampling order, plus allowed training labels."""

    rows: Rows
    labels: dict[ID, int]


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


def acs_cohort(data: Path, state: str) -> Cohort:
    """Select household representatives and release only prescribed source labels."""
    seen = set()
    houses: dict[str, tuple[bytes, tuple[str, str, int], Vector]] = {}
    with ZipFile(data / acs_file(state)) as archive:
        member = acs_member(state)
        with archive.open(member) as stream:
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
                if keep:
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
        return Cohort(rows, labels)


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


def gas_cohorts(data: Path) -> Iterator[tuple[int, Cohort]]:
    """Deduplicate chronologically; release labels only on retained source IDs."""
    seen: set[tuple[Decimal, ...]] = set()
    with ZipFile(data / "gas.zip") as archive:
        for period in range(1, 11):
            source = period <= 5
            rows: Rows = {}
            with archive.open(gas_member(period)) as stream:
                for n, line in enumerate(stream, 1):
                    features = sensor_features(line)
                    if features not in seen:
                        seen.add(features)
                        rows[period, n] = tuple(map(float, features))
            ranked = sorted(rows, key=lambda i: (key("knowwhen-v03", "uci224", *i), i))
            selected = {i: rows[i] for i in (ranked if source else ranked[:1024])}
            labels: dict[ID, int] = {}
            if source:
                with archive.open(gas_member(period)) as stream:
                    for n, line in enumerate(stream, 1):
                        if (period, n) in selected:
                            label = int(line.split(None, 1)[0])
                            if not 1 <= label <= 6:
                                raise ValueError(
                                    f"Invalid required source class in period {period}."
                                )
                            labels[period, n] = label
            yield period, Cohort(selected, labels)
