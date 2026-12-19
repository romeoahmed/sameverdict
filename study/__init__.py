"""Empirical design. All sources reduce to the same paired counts."""

from fractions import Fraction
from pathlib import Path
from typing import Literal, NamedTuple

BUDGET = 64
BUDGETS = (16, 32, BUDGET, 128)
DEADLINE = 6
ALPHA = Fraction(1, 20)
RUNS = Path("runs")
DATA = Path("data")


class Group(NamedTuple):
    title: str
    unit: Literal["label", "score", "vote"]
    budgets: tuple[int, ...] = (BUDGET,)

    @property
    def price(self) -> int:
        return 2 if self.unit == "score" else 1


GROUPS = {
    "binary": Group("Binary classification", "label", BUDGETS),
    "multiclass": Group("Multiclass classification", "label", BUDGETS),
    "wmt22": Group("WMT22", "score", BUDGETS),
    "wmt23": Group("WMT23", "score", BUDGETS),
    "arena": Group("Arena preferences", "vote"),
    "large_forest": Group("Large binary · logistic vs forest", "label"),
    "large_boosting": Group("Large binary · forest vs boosting", "label"),
}


class Comparison(NamedTuple):
    group: str
    source: str
    incumbent: str
    challenger: str
    total: int
    wins: int
    ties: int
    losses: int

    @property
    def population(self) -> tuple[int, int, int]:
        return self.wins, self.ties, self.losses

    @property
    def eligible(self) -> int:
        return sum(self.population)

    @property
    def gain(self) -> Fraction:
        """Count errors over the full test set and preferences over rated pairs."""
        size = self.total if GROUPS[self.group].unit == "label" else self.eligible
        return Fraction(self.wins - self.losses, size)

    def reverse(self) -> Comparison:
        return self._replace(
            incumbent=self.challenger,
            challenger=self.incumbent,
            wins=self.losses,
            losses=self.wins,
        )
