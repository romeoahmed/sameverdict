"""Execute a frozen whole-policy audit, revealing one affordable unit at a time."""

from dataclasses import dataclass
from fractions import Fraction
from math import factorial
from secrets import randbelow

from knowwhen.certificates import joint_pass
from knowwhen.diff import Diff, Unit
from knowwhen.ledger import Ledger
from knowwhen.tails import affordable_looks, shifted_pvalue


@dataclass(frozen=True, slots=True)
class Event:
    """Purchased labels for one indexed unit in the frozen difference."""

    stratum: str
    index: int
    labels: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class Result:
    """Whole-policy decision and ordered purchases."""

    events: tuple[Event, ...]
    approved: bool
    reason: str

    @property
    def cost(self) -> int:
        """Count labels in the observed transcript."""
        return sum(len(event.labels) for event in self.events)


def priority(size: int, gains: list[int], cost: int) -> Fraction:
    """Estimate variance reduction per next label with two pseudo-observations."""
    m = len(gains)
    numerator = (sum(z * z for z in gains) + 2) * (m + 2) - sum(gains) ** 2
    return Fraction(size**2 * numerator, cost * (m + 1) * (m + 2) ** 3)


def _purchase(unit: Unit, ledger: Ledger, binary: bool) -> tuple[int, ...]:
    labels = ledger.buy(unit.ids)
    if binary and any(y > 1 for y in labels):
        raise ValueError("Purchased label contradicts the declared binary domain.")
    return labels


def draw_seed(diff: Diff) -> int:
    """Draw an exact uniform rank for the two independent stratum permutations."""
    return randbelow(factorial(len(diff.singles)) * factorial(len(diff.pairs)))


def run(
    diff: Diff, ledger: Ledger, *, seed: int, alpha: Fraction, method: str = "joint"
) -> Result:
    """Audit one fixed candidate using a census, joint test or scheduled comparator."""
    if (
        type(seed) is not int
        or seed < 0
        or method not in ("joint", "scheduled")
        or not isinstance(alpha, Fraction)
        or not 0 < alpha < 1
    ):
        raise ValueError("Expected a known method and an exact level in (0, 1).")
    groups = {"S": diff.singles, "P": diff.pairs}
    gains: dict[str, list[int]] = {"S": [], "P": []}
    events: list[Event] = []

    def observe(h: str, index: int) -> None:
        unit = groups[h][index]
        labels = _purchase(unit, ledger, diff.binary)
        events.append(Event(h, index, labels))
        gains[h].append(unit.gain(labels))

    budget = ledger.remaining
    if diff.census_cost <= budget:
        for h, group in groups.items():
            for i in range(len(group)):
                observe(h, i)
        return Result(tuple(events), sum(gains["S"]) + sum(gains["P"]) > 0, "census")

    orders = {}
    for h, group in groups.items():
        order = list(range(len(group)))
        for j in range(len(order) - 1, 0, -1):
            seed, k = divmod(seed, j + 1)
            order[j], order[k] = order[k], order[j]
        orders[h] = order

    s, r = len(diff.singles), len(diff.pairs)
    if method == "scheduled":
        if budget < s:
            raise ValueError(
                "The scheduled comparator requires a single-stratum census."
            )
        for i in orders["S"]:
            observe("S", i)
        c = sum(gains["S"])
        if c > r or c <= -r:
            return Result(tuple(events), c > r, "determined")
        looks = affordable_looks(r, budget - s)
        for look in looks:
            for i in orders["P"][len(gains["P"]) : look]:
                observe("P", i)
            p = shifted_pvalue(
                gains["P"].count(1),
                gains["P"].count(-1),
                sampled=look,
                population=r,
                null_gain=-c,
            )
            if p <= alpha / len(looks):
                return Result(tuple(events), True, "certified")
    else:
        while available := [
            h
            for h, cost in (("S", 1), ("P", 2))
            if cost <= ledger.remaining and len(gains[h]) < len(groups[h])
        ]:
            h = max(
                available,
                key=lambda k: priority(len(groups[k]), gains[k], 1 if k == "S" else 2),
            )
            observe(h, orders[h][len(gains[h])])
            if joint_pass(s, r, gains["S"], gains["P"], alpha, binary=diff.binary):
                return Result(tuple(events), True, "certified")
    return Result(tuple(events), False, "budget")


@dataclass(frozen=True, slots=True)
class PrefixResult:
    """Positive-gain hybrid prefix, or zero to retain the baseline."""

    length: int
    gain: int
    events: tuple[Event, ...]
    selected_after_observation: bool


def inspect_prefix(
    diff: Diff,
    ledger: Ledger,
    order: tuple[tuple[str, int], ...],
    *,
    best: bool = False,
) -> PrefixResult:
    """Census a predeclared sequence; deploy its whole prefix or best completed prefix.

    Fixed mode requires all specified units to be affordable. Best mode stops at
    the first unaffordable unit and selects the earliest largest positive gain.
    """
    groups = {"S": diff.singles, "P": diff.pairs}
    if (
        type(best) is not bool
        or type(order) is not tuple
        or any(
            h not in groups or type(i) is not int or not 0 <= i < len(groups[h])
            for h, i in order
        )
        or len(set(order)) != len(order)
    ):
        raise ValueError("Expected distinct frozen unit indices.")
    if not best and sum(1 if h == "S" else 2 for h, _ in order) > ledger.remaining:
        raise ValueError("Fixed prefix is unaffordable.")
    total = highest = chosen = 0
    events = []
    for h, i in order:
        unit = groups[h][i]
        if len(unit.ids) > ledger.remaining:
            break
        labels = _purchase(unit, ledger, diff.binary)
        events.append(Event(h, i, labels))
        total += unit.gain(labels)
        if best and total > highest:
            highest, chosen = total, len(events)
    if not best and total > 0:
        highest, chosen = total, len(events)
    return PrefixResult(chosen, highest, tuple(events), best)
