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
            raise ValueError(f"Expected {len(self.ids)} labels for IDs {self.ids}.")
        return int(self.old_prediction != labels[0]) - int(
            self.new_prediction != labels[-1]
        )


@dataclass(frozen=True, slots=True)
class Diff:
    """Disjoint cost-one and cost-two units constructed by `freeze`."""

    singles: tuple[Unit, ...]
    pairs: tuple[Unit, ...]
    binary: bool = False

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
    if type(binary) is not bool:
        raise ValueError(f"binary must be a boolean, got {binary!r}.")
    if not old or len(old) != len(new):
        raise ValueError(
            f"Expected equal positive accepted counts, got {len(old)} and {len(new)}."
        )
    for name, policy in (("old", old), ("new", new)):
        for sample_id, prediction in policy.items():
            if not _natural(sample_id):
                raise ValueError(f"{name} has invalid sample ID {sample_id!r}.")
            if not _natural(prediction) or (binary and prediction > 1):
                raise ValueError(
                    f"{name}[{sample_id}] has invalid predicted class {prediction!r}."
                )
    singles = tuple(
        Unit(i, i, v, new[i]) for i, v in old.items() if i in new and v != new[i]
    )
    outgoing = (i for i in old if i not in new)
    incoming = (i for i in new if i not in old)
    pairs = tuple(
        Unit(i, j, old[i], new[j]) for i, j in zip(outgoing, incoming, strict=True)
    )
    return Diff(singles, pairs, binary)
