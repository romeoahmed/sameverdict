# Development

Use Python 3.15, the committed `uv.lock`, and the existing `src/` package layout.
The runtime stack is NumPy, SciPy, scikit-learn, Matplotlib, and threadpoolctl.

## Required checks

```sh
uv sync --locked
uv run ruff check .
uv run ruff format --check .
uv run ty check
uv run pytest
```

For packaging changes also run `uv build --no-sources`, then import the wheel and
invoke its CLI outside the checkout. For documentation changes check commands,
local links, citations, and both the syntax and meaning of mathematics. Do not
add a permanent rendering dependency for an editorial check.

To update dependencies, run `uv lock --upgrade`, then repeat the checks above.
pytest uses strict mode, imports tests via importlib, and treats warnings as errors.
Ranking and repair trials record fitting warnings. In restricted environments, point
`UV_CACHE_DIR` and `MPLCONFIGDIR` at writable temporary directories.

## Test contracts, then reproduce

| Boundary           | Independent checks                                                                                               |
| ------------------ | ---------------------------------------------------------------------------------------------------------------- |
| Scores and ranking | Tie enumeration, monotone-order invariance, analytical residual and distance examples, empty-selection semantics |
| Data and selection | Disjoint stratified identities, pinned archive parsing, Validation choice independent of Test queries            |
| Certification      | Combinatorial null size, interval coverage, endpoint-supremum identity, nested comparator tails, exact census    |
| Simulation         | Equal accepted counts, distinct queried endpoints, decisions independent of unqueried labels                     |
| Evidence           | Real fitted trial/report, corrupted protocols/arrays/decisions, strict JSON, fresh writes                        |

Use small fitted trials to exercise the CLI and audit. Test error counts,
purchased IDs and stopping decisions against independent calculations.
Record unfavorable research outcomes alongside favorable ones.

Tests establish contracts, audits establish saved-record consistency, and full
reproduction compares fitted arrays and scientific records. For numerical changes,
start with a small trial, then reproduce the affected frozen study. Preserve prior
raw outputs and source hashes; explain differences rather than overwrite them.
Complete commands and dated verification are in [reproducibility](reproducibility.md).

## Implementation references

| Official source                                                                                                                                                                                                                 | Project decision                                                                        |
| ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------- |
| [Python functional HOWTO](https://docs.python.org/3/howto/functional.html), [sorting HOWTO](https://docs.python.org/3/howto/sorting.html), [NumPy lexsort](https://numpy.org/doc/stable/reference/generated/numpy.lexsort.html) | Keep fitting and I/O explicit. Rank repair candidates by score, then by frozen tie key. |
| [NumPy copies/views](https://numpy.org/doc/stable/user/basics.copies.html), [broadcasting](https://numpy.org/doc/stable/user/basics.broadcasting.html)                                                                          | Input ownership, reusable local arrays, bounded distance blocks                         |
| [SciPy hypergeometric distribution](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.hypergeom.html)                                                                                                            | Direct survival tails rather than subtracting a CDF from one                            |
| [scikit-learn pitfalls](https://scikit-learn.org/stable/common_pitfalls.html)                                                                                                                                                   | Fit each pipeline on the rows available to its arm.                                     |
| [Matplotlib interfaces](https://matplotlib.org/stable/users/explain/figure/api_interfaces.html), [threadpoolctl](https://github.com/joblib/threadpoolctl)                                                                       | Explicit rendering objects and scoped native thread limits                              |
| [uv sync](https://docs.astral.sh/uv/concepts/projects/sync/), [build backend](https://docs.astral.sh/uv/concepts/build-backend/)                                                                                                | Locked packaged environment; no incidental upgrades                                     |
| [pytest](https://docs.pytest.org/en/stable/explanation/goodpractices.html), [Hypothesis](https://hypothesis.readthedocs.io/en/latest/tutorial/introduction.html)                                                                | Importlib mode and behavioral invariants                                                |
| [Ruff](https://docs.astral.sh/ruff/configuration/), [ty](https://docs.astral.sh/ty/reference/configuration/#error-on-warning)                                                                                                   | Extend Ruff defaults with project rules and use ty's default failure on warnings        |

Budget neighbors at equal distances retain purchase order under a stable sort.
[NumPy argsort](https://numpy.org/doc/stable/reference/generated/numpy.argsort.html)

A frozen dataclass can still contain mutable arrays. Leave caller-owned inputs
unchanged. Bind repeatedly used arrays from an open NPZ archive before looping
over methods because members load on access. [NumPy archive access](https://numpy.org/doc/stable/reference/generated/numpy.lib.npyio.NpzFile.html)

## Evidence in version control

Commit protocols, scripts, source, tests, environment configuration, and curated
reports. Keep downloaded archives in `data/` and raw trial evidence in `runs/`.
Both directories are local and ignored. Generate each run and report at a fresh
path. Historical manifests identify the source that produced them.

Curated reports include generated numerical tables and editorial interpretation.
Rebuild numerical results from audited runs. Record reproducibility checks in
[Reproducibility](reproducibility.md) and changes motivated by observed outcomes
in the [research record](research-direction.md).
