"""Freeze a panel and charge whole blocks before using any of their observations."""

from collections.abc import Callable, Mapping
from dataclasses import KW_ONLY, dataclass, field
from fractions import Fraction
from math import isfinite
from random import SystemRandom

from sameverdict.decision import DEFAULT_ALPHA, Rule
from sameverdict.schedule import Schedule

type ID = int | str
type Label = int | str | float
type Reader[K: ID] = Callable[[tuple[K, ...]], Mapping[K, Label]]
type Batch[K: ID] = tuple[tuple[K, Label], ...]


@dataclass(frozen=True, slots=True)
class Pair[K: ID]:
    """Two score IDs purchased together. A higher challenger score wins."""

    incumbent: K
    challenger: K


@dataclass(frozen=True, slots=True)
class Disagreement[K: ID]:
    """Two different predictions for one ID, settled by one class label."""

    id: K
    incumbent: ID
    challenger: ID

    def __post_init__(self) -> None:
        if self.incumbent == self.challenger:
            raise ValueError("Skip agreements before sampling.")


type Unit[K: ID] = K | Pair[K] | Disagreement[K]


def _ids[K: ID](unit: Unit[K]) -> tuple[K, ...]:
    match unit:
        case Pair(a, b):
            return a, b
        case Disagreement(i, _, _):
            return (i,)
        case _:
            return (unit,)


def _sign[K: ID](unit: Unit[K], answers: Mapping[K, Label]) -> int:
    match unit:
        case Pair(i, j):
            a, b = answers[i], answers[j]
            if isinstance(a, str) or isinstance(b, str):
                raise TypeError("Paired scores must be numeric.")
            return (b > a) - (b < a)
        case Disagreement(i, old, new):
            if not isinstance(answers[i], (int, str)):
                raise TypeError("Class labels must be integers or strings.")
            return (answers[i] == new) - (answers[i] == old)
        case _:
            vote = answers[unit]
            if type(vote) is not int or vote not in (-1, 0, 1):
                raise ValueError("Use -1 for loss, 0 for tie or 1 for win.")
            return vote


@dataclass(frozen=True, slots=True)
class Plan[K: ID]:
    """A fixed decision, public order and dispatch constraints."""

    rule: Rule
    units: tuple[Unit[K], ...]
    _: KW_ONLY
    extra: int = 0
    capacity: int | None = None
    static: bool = False
    prices: tuple[int, ...] | None = None
    schedule: Schedule = field(init=False, repr=False)

    def __post_init__(self) -> None:
        if not isinstance(self.units, tuple) or len(self.units) != self.rule.size:
            raise ValueError(
                "The ordered tuple of units must match the rule's horizon."
            )
        ids = [i for unit in self.units for i in _ids(unit)]
        if any(type(i) not in (int, str) for i in ids) or len(set(ids)) != len(ids):
            raise ValueError("Use distinct integer or string IDs across all units.")
        prices = (
            self.prices
            if self.prices is not None
            else tuple(len(_ids(u)) for u in self.units)
        )
        if len(prices) != len(self.units):
            raise ValueError("Each unit needs one price.")
        object.__setattr__(
            self, "schedule", Schedule(prices, self.extra, self.capacity)
        )

    @classmethod
    def compare(
        cls,
        incumbent: Mapping[K, ID],
        challenger: Mapping[K, ID],
        *,
        budget: int,
        alpha: Fraction = DEFAULT_ALPHA,
        margin: int = 0,
    ) -> Plan[K]:
        """Test whether the challenger saves more than margin errors on the batch."""
        if not incumbent or incumbent.keys() != challenger.keys():
            raise ValueError("Both classifiers must label the same nonempty batch.")
        if type(budget) is not int or budget < 0:
            raise ValueError("The label budget must be a nonnegative integer.")
        # Retain only IDs until the draw, which may be much smaller than the batch.
        changes: list[K] = []
        for i, old in incumbent.items():
            new = challenger[i]
            if type(old) not in (int, str) or type(new) not in (int, str):
                raise TypeError(
                    "Both classifiers must predict an integer or string class on every row."
                )
            if old != new:
                changes.append(i)
        m = min(budget, len(changes))
        rule = Rule.sign_test(len(changes), m, alpha, margin=margin)
        panel = SystemRandom().sample(changes, m)
        return cls(
            rule, tuple(Disagreement(i, incumbent[i], challenger[i]) for i in panel)
        )


@dataclass(frozen=True, slots=True)
class Receipt[K: ID]:
    """Keep raw observations grouped by feedback round for local replay."""

    approved: bool
    batches: tuple[Batch[K], ...]
    cost: int

    @property
    def rounds(self) -> int:
        return len(self.batches)

    @property
    def labels(self) -> int:
        return sum(map(len, self.batches))


def run[K: ID](plan: Plan[K], buy: Reader[K]) -> Receipt[K]:
    """One call buys every requested ID together. The reader must be atomic."""
    fixed = iter(plan.schedule.checkpoints(plan.rule.minimum)) if plan.static else None
    batches: list[Batch[K]] = []
    bought = wins = ties = losses = 0
    while True:
        approval_gap, retention_gap = plan.rule.gaps(wins, ties, losses)
        if approval_gap <= 0 or retention_gap <= 0:
            return Receipt(
                approval_gap <= 0, tuple(batches), plan.schedule.cumulative[bought]
            )
        end = (
            next(fixed)
            if fixed is not None
            else plan.schedule.end(bought, min(approval_gap, retention_gap))
        )
        units = plan.units[bought:end]
        ids = tuple(i for u in units for i in _ids(u))
        response = buy(ids)
        if response.keys() != set(ids):
            raise ValueError("Expected exactly the purchased IDs.")
        batch = tuple((i, response[i]) for i in ids)
        if any(
            type(v) not in (int, str, float)
            or (isinstance(v, float) and not isfinite(v))
            for _, v in batch
        ):
            raise ValueError("Expected finite numbers or class names.")
        batches.append(batch)
        answers = dict(batch)
        for unit in units:
            match _sign(unit, answers):
                case 1:
                    wins += 1
                case 0:
                    ties += 1
                case -1:
                    losses += 1
        bought = end


def verify[K: ID](plan: Plan[K], receipt: Receipt[K], truth: Mapping[K, Label]) -> None:
    """Replay against a trusted plan and source values for the purchased IDs only."""
    records = iter(receipt.batches)

    def replay(ids: tuple[K, ...]) -> Mapping[K, Label]:
        block = next(records, ())
        if tuple(i for i, _ in block) != ids:
            raise ValueError("Recorded purchase differs from the next scheduled block.")
        for i, value in block:
            source = truth.get(i)
            if type(source) is not type(value) or source != value:
                raise ValueError("Recorded label differs from its source.")
        return dict(block)

    if run(plan, replay) != receipt:
        raise ValueError("Incorrect verdict, charge or stopping round.")
