"""Exact permutation ranks with independent stratum orders and pooled interleaving."""

from collections.abc import Iterator
from math import comb, factorial
from secrets import randbelow

from knowwhen.diff import Diff


def draw_seed(diff: Diff) -> int:
    """Draw the rank of a uniform pooled permutation, including its stratum orders."""
    return randbelow(factorial(len(diff.singles) + len(diff.pairs)))


def rank_hex(rank: int) -> str:
    """Encode an arbitrary-size nonnegative permutation rank for JSON."""
    if type(rank) is not int or rank < 0:
        raise ValueError("Expected a nonnegative integer rank.")
    return format(rank, "x")


def read_rank(value: str) -> int:
    """Read a canonical lowercase hexadecimal rank without a decimal conversion."""
    result = int(value, 16)
    if rank_hex(result) != value:
        raise ValueError("Expected canonical hexadecimal.")
    return result


def orders(s: int, r: int, rank: int) -> tuple[tuple[list[int], list[int]], int]:
    """Decode the two low-order permutations and the residual membership rank."""
    groups = (list(range(s)), list(range(r)))
    for group in groups:
        for j in range(len(group) - 1, 0, -1):
            rank, k = divmod(rank, j + 1)
            group[j], group[k] = group[k], group[j]
    return groups, rank


def memberships(s: int, r: int, rank: int) -> Iterator[int]:
    """Unrank a uniform subset of singleton positions, in lexicographic order."""
    ways = comb(s + r, s)
    while s + r:
        first = ways * s // (s + r)
        if rank < first:
            yield 0
            s -= 1
            ways = first
        else:
            yield 1
            r -= 1
            rank -= first
            ways -= first
