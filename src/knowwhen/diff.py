"""Frozen differences between two equal-count selective policies."""

from collections.abc import Mapping
from dataclasses import dataclass


def _natural(x: object) -> bool:
    return type(x) is int and x >= 0


@dataclass(frozen=True, slots=True)
class Unit:
    """One shared prediction disagreement or one outgoing/incoming pair."""

    old_id: int
    new_id: int
    old_prediction: int
    new_prediction: int

    @property
    def ids(self) -> tuple[int, ...]:
        """Return distinct label requests in policy order."""
        if self.old_id == self.new_id:
            return (self.old_id,)
        return self.old_id, self.new_id

    def gain(self, labels: tuple[int, ...]) -> int:
        """Return old errors minus new errors on the purchased endpoints."""
        if len(labels) != len(self.ids):
            raise ValueError("Incomplete unit.")
        return int(self.old_prediction != labels[0]) - int(
            self.new_prediction != labels[-1]
        )


@dataclass(frozen=True, slots=True)
class Diff:
    """Disjoint cost-one and cost-two units in their frozen deployment order."""

    singles: tuple[Unit, ...]
    pairs: tuple[Unit, ...]
    binary: bool = False

    def __post_init__(self):
        """Validate disjoint, class-compatible frozen units."""
        seen = set()
        if type(self.binary) is not bool:
            raise ValueError("Expected a boolean class-domain flag.")
        for cost, units in enumerate((self.singles, self.pairs), 1):
            if type(units) is not tuple:
                raise ValueError("Freeze unit order as a tuple.")
            for unit in units:
                predictions = (unit.old_prediction, unit.new_prediction)
                if (
                    len(unit.ids) != cost
                    or seen.intersection(unit.ids)
                    or not all(_natural(x) for x in (*unit.ids, *predictions))
                    or (self.binary and max(predictions) > 1)
                    or (cost == 1 and predictions[0] == predictions[1])
                ):
                    raise ValueError("Invalid or overlapping difference unit.")
                seen.update(unit.ids)

    @property
    def census_cost(self) -> int:
        """Count labels needed to determine the risk difference exactly."""
        return len(self.singles) + 2 * len(self.pairs)


def freeze(
    old: Mapping[int, int], new: Mapping[int, int], *, binary: bool = False
) -> Diff:
    """Compare accepted ID-to-class maps, pairing exclusive IDs in insertion order.

    Each map's insertion order is part of the proposal. Reordering exclusive IDs
    changes matching and prefix policies, while preserving the full error delta.
    """
    if not old or len(old) != len(new):
        raise ValueError("Policies must accept the same positive count.")
    for policy in (old, new):
        if any(
            not _natural(i) or not _natural(v) or (binary and v > 1)
            for i, v in policy.items()
        ):
            raise ValueError("Invalid sample ID or predicted class.")
    singles = tuple(
        Unit(i, i, v, new[i]) for i, v in old.items() if i in new and v != new[i]
    )
    outgoing = (i for i in old if i not in new)
    incoming = (i for i in new if i not in old)
    pairs = tuple(
        Unit(i, j, old[i], new[j]) for i, j in zip(outgoing, incoming, strict=True)
    )
    return Diff(singles, pairs, binary)
