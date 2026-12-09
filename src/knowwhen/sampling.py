"""Exact permutation ranks with independent stratum orders and pooled interleaving."""

from collections.abc import Iterator, Sized
from hashlib import shake_256
from math import comb, factorial
from secrets import randbelow

from knowwhen.validation import is_natural


def derive_rank(master: str, domain: str, limit: int) -> int:
    """Derive a reproducible rank below limit by domain-separated SHAKE rejection.

    Masking and rejection avoid modulo bias under uniform XOF output. A finite
    master key gives pseudorandom draws. For fresh random ranks use draw_seed.
    """
    if not isinstance(master, str) or len(master) != 64:
        raise ValueError("master must be 64 lowercase hexadecimal characters.")
    key = bytes.fromhex(master)
    if key.hex() != master:
        raise ValueError("master must be 64 lowercase hexadecimal characters.")
    if not isinstance(domain, str) or not domain:
        raise ValueError("domain must be a nonempty string.")
    if not is_natural(limit) or limit == 0:
        raise ValueError("limit must be a positive integer.")
    label = domain.encode("utf-8")
    bits = limit.bit_length()
    length = (bits + 7) // 8
    prefix = shake_256(
        b"knowwhen.rank.v1\x00"
        + key
        + len(label).to_bytes(8)
        + label
        + length.to_bytes(8)
        + limit.to_bytes(length)
    )
    mask = (1 << bits) - 1
    counter = 0
    while True:
        attempt = prefix.copy()
        attempt.update(str(counter).encode("ascii"))
        rank = int.from_bytes(attempt.digest(length)) & mask
        if rank < limit:
            return rank
        counter += 1


def draw_seed(diff: Sized) -> int:
    """Draw the rank of a uniform pooled permutation, including its stratum orders."""
    return randbelow(factorial(len(diff)))


def rank_hex(rank: int) -> str:
    """Encode an arbitrary-size nonnegative permutation rank for JSON."""
    if not is_natural(rank):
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
    if not is_natural(rank) or not is_natural(size):
        raise ValueError("Expected a nonnegative size and integer rank.")
    order, remainder = _unrank(size, rank)
    if remainder:
        raise ValueError(f"Rank exceeds the permutation space of {size} units.")
    return order


def orders(s: int, r: int, rank: int) -> tuple[tuple[list[int], list[int]], int]:
    """Decode the two low-order permutations and the residual membership rank."""
    if not is_natural(rank):
        raise ValueError("Expected a nonnegative integer rank.")
    single, rank = _unrank(s, rank)
    paired, rank = _unrank(r, rank)
    if rank >= comb(s + r, s):
        raise ValueError(f"Rank exceeds the permutation space of {s + r} units.")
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
