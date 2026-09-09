# Reproducibility and evidence

## Run from the locked environment

```sh
uv sync --locked
uv run knowwhen run --output runs/reproduction
uv run knowwhen audit runs/reproduction
uv run knowwhen report runs/reproduction --output runs/reproduction-report
```

The defaults run five datasets, two models, and ten seeds. The [README](../README.md)
contains the complete extension command. Both runs and reports require fresh output
directories; there is no implicit resume or overwrite. Downloads and raw runs are
ignored by Git. A failed run remains available for inspection.

## What is stored

```text
<run>/manifest.json
<run>/<dataset>/<model>/<seed>/result.json
<run>/<dataset>/<model>/<seed>/predictions.npz
```

The manifest records protocol, candidate grid, dataset/model/seed product, dependency
versions, platform, and source/configuration hashes. Trial JSON records dataset
fingerprint, split sizes, iterations, warnings, timing, all candidate Validation AURCs,
selected parameters, ranking metrics, and policy outcomes. A null threshold with
`reject_all=true` represents negative infinity in strict JSON.

NPZ contains integer split identities, Reference/Validation/Test binary errors, selected
Validation/Test scores, and Test geometry. Two-dimensional tasks also save original Test
features. Arrays contain no objects and are loaded with pickle disabled. Fitted
estimators and rejected Test candidates are not serialized.

A report copies manifest and trial JSON, aggregates paired differences, and creates
Markdown and PNG. Extension reports also contain AUGRC, error counts, selected
strengths, actual coverage, and defined-risk counts. Compact reports are evidence
summaries; complete raw score arrays remain in local runs and can be regenerated.

## Audit scope

`audit` requires the exact trial product, consistent dataset fingerprints, all protocol
selectors, full ordered candidate grids, both policy budgets, and valid sample
partitions. It recomputes every saved ranking metric and policy outcome, checks
candidate minima, and rejects missing whole methods as well as corrupted metrics. Report
generation runs this audit before creating its destination.

The audit does not refit models, reconstruct unselected candidate scores, or compare the
manifest hashes with the currently installed source. Hash comparison is a separate
provenance check. Secondary AUGRC is computed during extension reporting rather than
replayed by `audit`. It cannot independently prove absence of leakage, dataset
authenticity, academic priority, or external validity. Source fingerprints identify
versions; they are not independent signatures. Scientific boundary review and semantic
tests remain necessary.

## Historical evidence and current source

| Evidence                                         | Meaning                                                             |
| ------------------------------------------------ | ------------------------------------------------------------------- |
| `runs/main-initial`, `runs/main`; `docs/results` | Original 100-trial study and its earlier reproduction               |
| `runs/extension`; `docs/extension-results`       | Exploratory 140-trial extension; original partitions reused         |
| `runs/cleanup-final`                             | Reproduction with the final rewritten package                       |
| `docs/projection-results`                        | Post-experiment deterministic illustration, not a learned benchmark |

Historical manifest hashes describe historical source. They must not be edited to
pretend the current rewrite produced the earlier artifacts. The cleanup compares all
arrays and selector records with `runs/extension`; its outcome is recorded in the
verification record below. Repeating identical observations does not increase the
independent statistical sample size.

The first extension recorded a joblib physical-core-query warning on Digits/logistic
seed 0. It falls back to logical-core discovery; numerical computation still uses one
thread. That warning remains in the historical evidence. RNG seeds, candidate order,
dependencies, and thread count are controlled, but floating-point behavior may still
vary on other hardware. Timings are descriptive, not test assertions.

The separate projection script uses midpoint quadrature at 31 slopes. It verifies an
oracle squared-error identity and produces PNG and JSON in a fresh directory. It is
explanatory evidence and must not be added to the fitted-trial count.

## Verification record

On 2026-09-09, the rewritten pipeline reproduced all 140 extension trials in
`runs/cleanup-final`. All 5,940 arrays and all selector records matched `runs/extension`
exactly; package-source and configuration hashes matched the reproduction manifest.
Rebuilt summary and diagnostic JSON matched the original compact report. Timings and
captured environment warnings were treated separately from scientific outcomes. The
repeated run is not new independent evidence.

The earlier implementation review passed locked environment synchronization, Ruff
lint/format, unsuppressed ty checks, 29 tests, source/wheel builds, and a wheel
import/CLI smoke check outside the checkout. All 125 mathematical expressions parsed
with a temporary KaTeX 0.18.7 checker, local Markdown links resolved, and the main
paper's 13 numbered references were all used. Formula parsing checks syntax; the
arguments were reviewed separately. These are dated observations, not a claim that
future edits have already passed the same checks.

Raw evidence is local and ignored. A fresh clone can read the compact JSON and figures,
but must regenerate raw arrays before running `knowwhen audit`; that CLI does not audit
`docs/results` directly. For a public archival release, deposit a selected raw run and
its exact source/environment in an external research archive and link its persistent
identifier here. No such deposit currently exists.
