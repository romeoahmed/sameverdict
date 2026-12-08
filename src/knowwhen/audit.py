"""Execute a frozen whole-policy audit, revealing one affordable unit at a time."""

from dataclasses import dataclass
from fractions import Fraction
from math import factorial

from knowwhen.allocation import select
from knowwhen.certificates import directional_pass, joint_pass
from knowwhen.diff import Diff, Unit
from knowwhen.ledger import Ledger
from knowwhen.sampling import draw_seed, memberships, orders
from knowwhen.tails import fixed_pass, shifted_pvalue

__all__ = ["Event", "PrefixResult", "Result", "draw_seed", "inspect_prefix", "run"]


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


def _purchase(unit: Unit, ledger: Ledger, binary: bool) -> tuple[int, ...]:
    labels = ledger.buy(unit.ids)
    if binary and any(y > 1 for y in labels):
        raise ValueError("Purchased label contradicts the declared binary domain.")
    return labels


def _looks(limit, first, method):
    if method in {"terminal", "pooled"}:
        return (limit,) if limit else ()
    doubled = tuple(
        first << i for i in range(limit.bit_length()) if first << i <= limit
    )
    if method == "doubling" or not limit or limit in doubled:
        return doubled
    return (*doubled, limit)


def run(
    diff: Diff,
    ledger: Ledger,
    *,
    seed: int,
    alpha: Fraction,
    method: str = "joint",
    allocation: str = "variance",
) -> Result:
    """Audit one frozen candidate under a declared certificate and sampling design."""
    groups = (diff.singles, diff.pairs)
    s, r = sizes = tuple(map(len, groups))
    anytime = method in {"joint", "directional"}
    if (
        type(seed) is not int
        or not 0 <= seed < factorial(s + r)
        or method
        not in {
            "joint",
            "directional",
            "terminal",
            "scheduled",
            "doubling",
            "pooled",
            "fixed",
        }
        or allocation
        not in {"single", "proportional", "variance", "information", "pooled"}
        or (not anytime and allocation != "variance")
        or not isinstance(alpha, Fraction)
        or not 0 < alpha < 1
    ):
        raise ValueError("Invalid rank, level, allocation or method.")
    gains: tuple[list[int], list[int]] = ([], [])
    events: list[Event] = []

    def observe(h, index):
        unit = groups[h][index]
        labels = _purchase(unit, ledger, diff.binary)
        events.append(Event(("S", "P")[h], index, labels))
        gains[h].append(unit.gain(labels))

    def decided(approved, reason):
        return Result(tuple(events), approved, reason)

    budget = ledger.remaining
    if diff.census_cost <= budget:
        for h, group in enumerate(groups):
            for i in range(len(group)):
                observe(h, i)
        return decided(sum(map(sum, gains)) > 0, "census")

    order, rank = orders(s, r, seed)
    pooled = memberships(s, r, rank)
    single, paired = gains

    def next_unit(h):
        observe(h, order[h][len(gains[h])])

    def tail(z, size, offset=0):
        return shifted_pvalue(
            z.count(1), z.count(-1), sampled=len(z), population=size, null_gain=offset
        )

    if anytime or method == "fixed":
        design = "proportional" if method == "fixed" else allocation
        test = directional_pass if method == "directional" else joint_pass
        while available := [
            h
            for h in range(2)
            if h + 1 <= ledger.remaining and len(gains[h]) < sizes[h]
        ]:
            if design == "pooled":
                if ledger.remaining < 2:
                    break
                h = next(pooled)
            else:
                h = select(design, sizes, gains, available)
            next_unit(h)
            if anytime and test(s, r, single, paired, alpha, binary=diff.binary):
                return decided(True, "certified")
        if method == "fixed" and fixed_pass(s, r, single, paired, alpha):
            return decided(True, "certified")
    elif method == "pooled" or s > budget:
        # A new look is decided only from completed cost, before seeing the
        # next unit's stratum. At budget 1 the experiment makes no purchases.
        looks = _looks(budget, 16, "pooled" if method == "scheduled" else method)
        for limit in looks:
            while budget - ledger.remaining + 2 <= limit:
                next_unit(next(pooled))
            if tail(single + paired, s + r) <= alpha / len(looks):
                return decided(True, "certified")
    else:
        for index in order[0]:
            observe(0, index)
        c = sum(single)
        if c > r or c <= -r:
            return decided(c > r, "determined")
        looks = _looks(min(r, (budget - s) // 2), 8, method)
        for look in looks:
            while len(paired) < look:
                next_unit(1)
            if tail(paired, r, -c) <= alpha / len(looks):
                return decided(True, "certified")
    return decided(False, "budget")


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
