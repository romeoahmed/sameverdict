"""Check an installed wheel in an empty environment outside the checkout."""

import re
import subprocess
import sys
from importlib.metadata import metadata, requires, version
from pathlib import Path

import sameverdict


def smoke(wheel: Path) -> None:
    """Exercise the installed distribution and each self-contained README example."""
    assert Path(sameverdict.__file__).is_relative_to(sys.prefix)
    assert version("sameverdict") == wheel.name.split("-")[1]
    assert not requires("sameverdict")
    assert all(getattr(sameverdict, name) is not None for name in sameverdict.__all__)
    readme = metadata("sameverdict")["Description"]
    examples = re.findall(r"^```python\n(.*?)^```$", readme, re.MULTILINE | re.DOTALL)
    assert examples
    for snippet in examples:
        subprocess.run([sys.executable, "-I", "-W", "error", "-c", snippet], check=True)


if __name__ == "__main__":
    smoke(Path(sys.argv[1]))
