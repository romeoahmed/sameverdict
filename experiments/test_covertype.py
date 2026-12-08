"""Check the geographic study's pre-reveal boundary on a synthetic plan."""

import json
from hashlib import sha256

import pytest

from .covertype import field_inputs


def test_reject_an_out_of_range_rank_before_opening_the_archive(tmp_path):
    """A valid map digest alone cannot authorize a misranked field run."""
    maps = {"batch": {name: [[0, 1]] for name in ("LR", "HG", "MLP", "LOCAL")}}
    encoded = json.dumps(maps).encode()
    (tmp_path / "maps.json").write_bytes(encoded)
    sealed = tmp_path / "ranks.json"
    # Identical maps have only rank zero.
    sealed.write_text(
        json.dumps(
            {
                "plan_sha256": sha256(encoded).hexdigest(),
                "ranks": {"batch/LR-HG": ["0", "0", "1"]},
            }
        )
    )
    with pytest.raises(ValueError, match="Invalid frozen ranks for batch/LR-HG"):
        field_inputs(tmp_path / "absent.gz", tmp_path, sealed)
