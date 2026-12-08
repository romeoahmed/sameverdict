"""Properties of the persisted draw schedule and its permutation code."""

from math import factorial

import pytest
from hypothesis import given
from hypothesis import strategies as st

from knowwhen import derive_rank, rank_hex, read_rank
from knowwhen.sampling import permutation


@given(st.binary(min_size=32, max_size=32), st.text(min_size=1), st.integers(0, 80))
def test_derived_rank_round_trips_through_its_permutation(key, domain, size):
    """Invert the ordered Fisher-Yates swaps independently on every sampled rank."""
    bound = factorial(size)
    rank = derive_rank(key.hex(), domain, bound)
    assert 0 <= rank < bound
    assert read_rank(rank_hex(rank)) == rank
    order = permutation(size, rank)
    assert sorted(order) == list(range(size))

    remaining = list(range(size))
    recovered, factor = 0, 1
    for end in reversed(range(1, size)):
        index = remaining.index(order[end])
        recovered += factor * index
        factor *= end + 1
        remaining[index] = remaining[end]
        remaining.pop()
    assert recovered == rank


def test_shake_vectors_include_rejection_and_domain_separation():
    """Fixed byte-level examples bind counter retries, masking and rank bounds."""
    master = bytes(range(32)).hex()
    # Raw candidates at limit 3 are 3 then 2. At limit 6 they are 7 then 0.
    assert [derive_rank(master, "[design,4]", k) for k in (1, 3, 6, 24, 120)] == [
        0,
        2,
        0,
        16,
        98,
    ]
    assert derive_rank(master, "[design,4]", 2**256) != derive_rank(
        master, "[design,5]", 2**256
    )
    for invalid in (True, 0, -1):
        with pytest.raises(ValueError, match="limit"):
            derive_rank(master, "test", invalid)
