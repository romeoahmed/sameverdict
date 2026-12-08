"""Exact permutation ranks with independent stratum orders and pooled interleaving."""

from collections.abc import Iterator, Sized
from math import comb, factorial
from secrets import randbelow


def draw_seed(diff: Sized) -> int:
    """Draw the rank of a uniform pooled permutation, including its stratum orders."""
    return randbelow(factorial(len(diff)))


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


def _unrank(size: int, rank: int) -> tuple[list[int], int]:
    indices = list(range(size))
    for j in range(size - 1, 0, -1):
        rank, k = divmod(rank, j + 1)
        indices[j], indices[k] = indices[k], indices[j]
    return indices, rank


def permutation(size: int, rank: int) -> list[int]:
    """Decode a rank in [0, size!) into a single uniform purchase order."""
    if type(rank) is not int or rank < 0 or size < 0:
        raise ValueError("Expected a nonnegative size and integer rank.")
    order, remainder = _unrank(size, rank)
    if remainder:
        raise ValueError(f"Rank exceeds the permutation space of {size} units.")
    return order


def orders(s: int, r: int, rank: int) -> tuple[tuple[list[int], list[int]], int]:
    """Decode the two low-order permutations and the residual membership rank."""
    single, rank = _unrank(s, rank)
    paired, rank = _unrank(r, rank)
    return (single, paired), rank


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
