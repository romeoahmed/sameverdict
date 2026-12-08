"""Frozen differences between two equal-count selective policies."""

from collections.abc import Mapping
from dataclasses import dataclass
from math import isfinite

type Difficulty = tuple[Mapping[int, float], Mapping[int, float]]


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

    def __len__(self) -> int:
        """Count the units in the pooled permutation."""
        return len(self.singles) + len(self.pairs)

    @property
    def census_cost(self) -> int:
        """Count labels needed to determine the risk difference exactly."""
        return len(self.singles) + 2 * len(self.pairs)


def validate_policy(policy: Mapping[int, int], name: str, classes: int | None) -> None:
    """Check accepted row IDs and the declared prediction alphabet."""
    for sample_id, prediction in policy.items():
        if not _natural(sample_id):
            raise ValueError(f"{name} has invalid sample ID {sample_id!r}.")
        if not _natural(prediction) or (classes is not None and prediction >= classes):
            raise ValueError(
                f"{name}[{sample_id}] has invalid predicted class {prediction!r}."
            )


def exclusive_ids(
    policy: Mapping[int, int],
    other: Mapping[int, int],
    scores: Mapping[int, float] | None,
) -> list[int]:
    """Order exclusive IDs by frozen error score, breaking ties by row ID."""
    ids = [i for i in policy if i not in other]
    if scores is None:
        return ids
    for i in ids:
        if i not in scores or not isfinite(scores[i]):
            raise ValueError(f"Missing or nonfinite difficulty for ID {i}.")
    return sorted(ids, key=lambda i: (scores[i], i))


def freeze(
    old: Mapping[int, int],
    new: Mapping[int, int],
    *,
    binary: bool = False,
    match_by: Difficulty | None = None,
) -> Diff:
    """Compare equal-sized accepted maps and freeze their exclusive-ID matching.

    A pair of difficulty-score maps matches like ranks on each side, using ID
    ties. Only exclusive IDs are reordered. With no scores, map insertion
    order defines the matching as in the frozen equal-coverage study.
    """
    if type(binary) is not bool:
        raise ValueError(f"binary must be a boolean, got {binary!r}.")
    if not old or len(old) != len(new):
        raise ValueError(
            f"Expected equal positive accepted counts, got {len(old)} and {len(new)}."
        )
    validate_policy(old, "old", 2 if binary else None)
    validate_policy(new, "new", 2 if binary else None)
    singles = tuple(
        Unit(i, i, v, new[i]) for i, v in old.items() if i in new and v != new[i]
    )
    old_scores, new_scores = (None, None) if match_by is None else match_by
    outgoing = exclusive_ids(old, new, old_scores)
    incoming = exclusive_ids(new, old, new_scores)
    pairs = tuple(
        Unit(i, j, old[i], new[j]) for i, j in zip(outgoing, incoming, strict=True)
    )
    return Diff(singles, pairs, binary)
