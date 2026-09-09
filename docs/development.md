# Development

Use Python 3.14 and `uv sync --locked`, then run tools through `uv run`. The standard
`src/` layout and `uv_build` produce an installable package. NumPy, SciPy, scikit-learn,
Matplotlib, and threadpoolctl are the complete runtime stack. The exploratory methods
use the same runtime dependencies.

## Checks

```sh
uv sync --locked
uv run ruff check .
uv run ruff format --check .
uv run ty check --error-on-warning
uv run pytest
uv build --no-sources
```

Run lint, type, and test checks for code or environment changes; run the build check for
packaging changes. Documentation edits require link, notation, and claim/evidence
checks, without rerunning the full benchmark.

Audit a completed experiment separately with `uv run knowwhen audit <run>`. Tests
establish semantics; an audit establishes saved-record consistency; reproduction
compares actual fitted results. None replaces scientific review.

Ruff selects explicit rule families and NumPy docstrings. ty uses ordinary project and
environment discovery, without ignored diagnostics. pytest uses native `pytest.toml`,
strict mode, importlib imports, and warnings as errors.

One exception matches only scikit-learn's Digits-loader `ndarray.shape`
deprecation under NumPy 2.5: message, category, and emitting module are constrained.
Reassess it when upgrading those libraries. Fitting warnings are captured in trial
evidence, not silently filtered. In restricted environments, set `UV_CACHE_DIR`
and `MPLCONFIGDIR` to writable temporary directories if necessary.

## Tests worth keeping

- Exhaustive tie randomization and permutation/increasing-transform invariance.
- Attainable coverage boundaries and undefined empty-selection risk.
- Independent pairwise AUGRC and harmonic AURC error-swap identities.
- Residual identities, calibration semantics, and shrinkage counterexamples.
- Disjoint reproducible sample partitions and Test-batch-independent selection
  for every local method.
- Real fitted trial replay, extension preservation, and derived report generation.
- Rejection of deleted selectors/candidates/policies and invalid persisted arrays.

Hypothesis explores bounded numeric cases. One fixture shares a real fitted trial across
isolated copies for evidence-damage tests. Tests avoid trained-weight snapshots, timing
limits, library mocks, and assertions that a research method must improve accuracy.
Failed scientific hypotheses stay in the research record.

## Official practices reviewed on 2026-09-09

| Source                                                                                                                                                           | Applied decision                                                   |
| ---------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------ |
| [Python functional HOWTO](https://docs.python.org/3.14/howto/functional.html)                                                                                    | Explicit inputs/results; effects at boundaries; ordinary iteration |
| [uv project layout](https://docs.astral.sh/uv/concepts/projects/layout/), [build backend](https://docs.astral.sh/uv/configuration/build-backend/)                | Locked packaged src layout; no extra build system                  |
| [Ruff](https://docs.astral.sh/ruff/linter/), [ty](https://docs.astral.sh/ty/configuration/)                                                                      | Explicit lint rules and unsuppressed type diagnostics              |
| [pytest](https://docs.pytest.org/en/stable/explanation/goodpractices.html), [Hypothesis](https://hypothesis.readthedocs.io/en/latest/tutorial/introduction.html) | Importlib imports and meaningful invariant exploration             |
| [NumPy unique](https://numpy.org/doc/stable/reference/generated/numpy.unique.html)                                                                               | Avoid another unique-value ordering after an explicit sort         |
| [SciPy scalar optimization](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.minimize_scalar.html)                                            | Bounded positive-temperature fit with convergence check            |
| [scikit-learn pitfalls](https://scikit-learn.org/stable/common_pitfalls.html)                                                                                    | Train-only preprocessing pipelines and held-out evaluation         |
| [Matplotlib interfaces](https://matplotlib.org/stable/users/explain/figure/api_interfaces.html)                                                                  | Explicit Figure/Agg rendering without pyplot global state          |
| [threadpoolctl](https://github.com/joblib/threadpoolctl)                                                                                                         | Scoped native thread limits                                        |

The lockfile and executed checks establish compatibility. Implementation choices should
clarify the experiment and keep its search space explicit.

## Repository contents

| Treatment             | Content                                                                                               | Reason                                                                            |
| --------------------- | ----------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------- |
| Version               | `src/`, `tests/`, `scripts/projection_check.py`                                                       | Implementation, scientific invariants, executable analytical illustration         |
| Version               | `pyproject.toml`, `uv.lock`, `.python-version`, `pytest.toml`, `.gitignore`, `AGENTS.md`              | Reproducible environment and shared working rules                                 |
| Version               | README, paper, protocols, research record, citation audit, architecture, development, reproducibility | Reader guidance and preserved research decisions                                  |
| Version               | `docs/results/`, `docs/extension-results/`, `docs/projection-results/`                                | Selected evidence supporting the paper, including failures and provenance         |
| Ignore locally        | `.venv/`, tool caches, `data/`, `runs/`, coverage output                                              | Machine-specific or reproducible working material; raw runs retain research value |
| Ignore locally        | `.env` variants and OS metadata                                                                       | Local credentials and machine noise; sanitized environment examples are allowed   |
| Delete when redundant | Old distributions, OS metadata, duplicate progress reports                                            | Regenerable packaging output or information already in durable documentation      |

Ignoring a file does not mean deleting it. Preserve raw exploratory runs until research
provenance is archived or intentionally retired. Do not broadly ignore JSON, PNG,
notebooks, or all hidden directories: those rules can hide legitimate evidence or future
shared tooling. Editor/agent preferences belong in personal Git excludes unless the
repository deliberately adopts shared settings.

The curated per-trial JSON explains chosen configurations and negative outcomes; keep it
even though reports are generated. The two study manifests identify distinct research
stages. Reducing duplication would require changing the report/evidence format, not
simply deleting one study's records. Large future raw archives belong in a research
archive or release asset, with a durable link, rather than ordinary Git history.

Do not maintain a separate cleanup-completion document or a manually updated test count
in README. Dated verification belongs in reproducibility notes; scientific exploration
remains in the research record. Add a changelog when releases exist, not as a substitute
for version history.

Before public release, the author must choose a license and verify attribution. Add
citation metadata when author names and a stable repository/release URL are confirmed;
never invent a DOI, publication venue, or release date. Automated checks are useful once
a hosting platform is chosen; full benchmark runs should remain an explicit research
action rather than every-commit CI.

These boundaries follow [Git's ignore semantics](https://git-scm.com/docs/gitignore),
[uv's lockfile guidance](https://docs.astral.sh/uv/guides/projects/#uvlock), and
[GitHub's citation-file guidance](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/about-citation-files).
Already tracked files are not removed from the index by adding an ignore rule.
