# Development

Use Python 3.14, the committed `uv.lock`, and the existing `src/` package layout.
The runtime stack is NumPy, SciPy, scikit-learn, Matplotlib, and threadpoolctl.
The research extensions use those same dependencies.

## Required checks

```sh
uv sync --locked
uv run ruff check .
uv run ruff format --check .
uv run ty check --error-on-warning
uv run pytest
```

For packaging changes also run `uv build --no-sources`, then import the wheel and
invoke its CLI outside the checkout. For documentation changes check commands,
local links, citations, and both the syntax and meaning of mathematics. Do not
add a permanent rendering dependency for an editorial check.

pytest uses one native `pytest.toml`: strict mode, importlib imports, warnings as
errors. The one narrow exception covers scikit-learn's Digits-loader shape
assignment warning under NumPy 2.5; reassess it when those dependencies change.
Trial fitting warnings are captured in evidence. Ruff and ty have no blanket
suppression. In restricted environments, point `UV_CACHE_DIR` and `MPLCONFIGDIR`
at writable temporary directories.

## Test contracts, then reproduce

| Boundary           | Independent checks                                                                                               |
| ------------------ | ---------------------------------------------------------------------------------------------------------------- |
| Scores and ranking | Tie enumeration, monotone-order invariance, analytical residual and distance examples, empty-selection semantics |
| Data and selection | Disjoint stratified identities, pinned archive parsing, Validation choice independent of Test queries            |
| Certification      | Combinatorial null size, interval coverage, endpoint-supremum identity, nested comparator tails, exact census    |
| Simulation         | Accepted-count preservation, pairing variance identity, unqueried labels cannot change early decisions           |
| Evidence           | Real fitted trial/report, corrupted protocols/arrays/decisions, strict JSON, fresh writes                        |

Hypothesis cases are bounded. Fitted fixtures are shared only across isolated
copies. Avoid trained-weight snapshots, library-internal mocks, timing thresholds,
and assertions that a research method must beat a baseline. A negative experiment
belongs in the research record, not in a failing performance test.

Tests establish contracts, audits establish saved-record consistency, and full
reproduction compares fitted arrays and scientific records. For numerical changes,
start with a small trial, then reproduce the affected frozen study. Preserve prior
raw outputs and source hashes; explain differences rather than overwrite them.
Complete commands and dated verification are in [reproducibility](reproducibility.md).

## Official practices applied

Reviewed on 2026-09-09 against the installed stack:

| Official source                                                                                                                                                  | Project decision                                                                              |
| ---------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------- |
| [Python functional HOWTO](https://docs.python.org/3.14/howto/functional.html), [dataclasses](https://docs.python.org/3/library/dataclasses.html)                 | Explicit transformations and effects; frozen records without claiming deep array immutability |
| [NumPy copies/views](https://numpy.org/doc/stable/user/basics.copies.html), [broadcasting](https://numpy.org/doc/stable/user/basics.broadcasting.html)           | Input ownership, reusable local arrays, bounded distance blocks                               |
| [SciPy hypergeometric distribution](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.hypergeom.html)                                             | Direct survival tails rather than subtracting a CDF from one                                  |
| [scikit-learn pitfalls](https://scikit-learn.org/stable/common_pitfalls.html)                                                                                    | Train-only preprocessing pipelines; explicit seeds and split roles                            |
| [Matplotlib interfaces](https://matplotlib.org/stable/users/explain/figure/api_interfaces.html), [threadpoolctl](https://github.com/joblib/threadpoolctl)        | Explicit rendering objects and scoped native thread limits                                    |
| [uv sync](https://docs.astral.sh/uv/concepts/projects/sync/), [build backend](https://docs.astral.sh/uv/configuration/build-backend/)                            | Locked packaged environment; no incidental upgrades                                           |
| [pytest](https://docs.pytest.org/en/stable/explanation/goodpractices.html), [Hypothesis](https://hypothesis.readthedocs.io/en/latest/tutorial/introduction.html) | Importlib mode and behavioral invariants                                                      |
| [Ruff](https://docs.astral.sh/ruff/linter/), [ty](https://docs.astral.sh/ty/configuration/)                                                                      | Explicit lint families and normal type discovery                                              |

These sources guide implementation decisions. They do not establish the scientific
validity of a new selector or replace the project's mathematical arguments.

## Repository policy

Version source, tests, research scripts, environment configuration, protocols,
the paper, exploration history, and curated evidence. Keep downloaded
`data/`, raw `runs/`, environments, caches, and distribution builds local. Ignoring
raw evidence is not permission to delete it. Do not broadly ignore JSON, figures,
or hidden directories that could contain legitimate shared material.

Generated result directories are research evidence, not disposable build output.
Rebuild reports from audited runs into fresh paths; keep historical manifests
attached to their original source. Store a future large raw-data release in a
research archive with a persistent link. No external archival release exists yet.
Repository licensing and author-approved citation metadata remain release decisions;
do not invent a license, DOI, venue, or author list. Keep verification notes here
or in reproducibility. Keep editorial interpretation in overview pages and
preserve numerical table bodies in curated reports. Avoid task-completion reports
and duplicate agent instructions. The shared working rules are in [AGENTS.md](../AGENTS.md).
