"""Check an installed wheel in an empty environment outside the checkout."""

import re
import subprocess
import sys
from fractions import Fraction
from importlib.metadata import metadata, requires, version
from pathlib import Path

import knowwhen as kw


def smoke(wheel: Path) -> None:
    """Exercise the installed distribution, README examples and spawned audit API."""
    assert Path(kw.__file__).is_relative_to(sys.prefix)
    assert version("knowwhen") == wheel.name.split("-")[1]
    assert not requires("knowwhen")
    assert set(kw.__all__) == {
        "Allocation",
        "AuditWorker",
        "ChowDiff",
        "ChowMethod",
        "ChowResult",
        "Diff",
        "Event",
        "Ledger",
        "Method",
        "Result",
        "derive_rank",
        "draw_seed",
        "freeze",
        "freeze_chow",
        "rank_hex",
        "read_rank",
        "run",
        "run_chow",
        "verify",
        "verify_chow",
        "verify_chow_design",
        "verify_design",
    }
    assert all(getattr(kw, name) is not None for name in kw.__all__)
    readme = metadata("knowwhen")["Description"]
    examples = re.findall(r"^```python\n(.*?)^```$", readme, re.MULTILINE | re.DOTALL)
    assert len(examples) == 2
    for snippet in examples:
        subprocess.run([sys.executable, "-I", "-c", snippet], check=True)

    seed = kw.derive_rank("00" * 32, "smoke", 1)
    assert seed == kw.read_rank(kw.rank_hex(seed)) == 0
    old, new, truth = {0: 0}, {0: 1}, {0: 1}
    paired = kw.freeze(old, new, binary=True)
    kw.verify_design(paired, old, new, binary=True)
    with kw.AuditWorker(paired, truth) as worker:
        switch = worker.run(1, seed=seed)
    kw.verify(paired, switch, budget=1, seed=seed, truth=truth)
    assert switch.approved
    assert switch.cost == 1

    price = Fraction(1, 4)
    individual = kw.freeze_chow(old, {}, reject_cost=price)
    kw.verify_chow_design(individual, old, {}, reject_cost=price)
    with kw.AuditWorker(individual, truth) as worker:
        cut = worker.run(1, seed=seed)
    kw.verify_chow(individual, cut, budget=1, seed=seed, truth=truth)
    assert cut.approved
    assert cut.cost == 1


if __name__ == "__main__":
    smoke(Path(sys.argv[1]))
