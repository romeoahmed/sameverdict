# Reproducibility and evidence

Use Python 3.14 and `uv sync --locked` from the repository root. Dataset downloads
are cached in `data/`; raw runs remain in `runs/`. Use a fresh run and report path
for every execution. There is no automatic resume or overwrite. Report generation
always audits its input first; `knowwhen audit <run>` performs replay alone.

## Complete study commands

### Original ranking: 100 fits

```sh
uv sync --locked
uv run knowwhen run --output runs/reproduction
uv run knowwhen report runs/reproduction --output runs/reproduction-report
```

Defaults are five datasets, logistic/MLP classifiers, seeds 0–9. Digits is bundled;
Covertype downloads once. Synthetic generation is independent of split seeds.

### Locality/shrinkage extension: 140 fits

```sh
uv run knowwhen run --extended \
  --datasets local_noise uniform_noise moons digits covertype spambase banknote \
  --output runs/extension-repeat
uv run knowwhen report runs/extension-repeat --output runs/extension-repeat-report
uv run python scripts/projection_check.py --output runs/projection-check
```

`--extended` adds selectors; additional datasets must be named. The extension
reuses the original 100 combinations and adds 40. The projection script illustrates
an oracle identity using 31 slopes and 20,000 balanced quadrature points; it adds
no fitted trials or independent empirical evidence.

### Fixed-batch repair: 210 development and 90 new-dataset fits

```sh
uv run knowwhen repair \
  --datasets local_noise uniform_noise moons digits covertype spambase banknote \
  --seeds 100 101 102 103 104 105 106 107 108 109 --output runs/repair-development
uv run knowwhen report runs/repair-development --output runs/repair-development-report
uv run knowwhen repair --datasets magic htru2 letter \
  --seeds 200 201 202 203 204 205 206 207 208 209 --output runs/repair-new-data
uv run knowwhen report runs/repair-new-data --output runs/repair-new-data-report
uv run python scripts/repair_power.py --output runs/repair-power
uv run python scripts/repair_comparison.py runs/repair-development \
  --output runs/repair-development-comparison
uv run python scripts/repair_comparison.py runs/repair-new-data \
  --output runs/repair-new-data-comparison
```

Repair defaults to three classifiers and 100 audit randomizations per matching.
Its default seeds are 0–9 for convenience; the main-study seeds must be supplied
as above. The power script currently produces v3 with five certificates; the
comparison script produces supplement v2 with both conditional KL and binomial
comparators. The fitted `paired-repair-v1` design is unchanged. Earlier versions'
numbers and amendment chronology remain in [the protocol](repair-protocol.md).

## Evidence format

```text
<run>/manifest.json
<run>/<dataset>/<model>/<seed>/result.json
<run>/<dataset>/<model>/<seed>/predictions.npz
```

| Record     | Ranking study                                                                                             | Repair study                                                                                                      |
| ---------- | --------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------- |
| Manifest   | Protocol, grid, trial product, source/configuration hashes, environment                                   | Same provenance plus proposals, caps, coverages, looks, alpha, repetitions                                        |
| Trial JSON | Dataset fingerprint, split sizes, warnings/time/iterations, candidate AURCs, choices, metrics, thresholds | Fingerprint, splits, warnings/time, availability, frozen choices, batch gains, each algorithm's stopping decision |
| NPZ        | Split identities, binary errors, selected Validation/Test scores, Test geometry                           | Split identities, errors, all Validation proposals, selected batch scores, tie/sampling/matching permutations     |

Two-dimensional ranking tasks also save original Test features. Fitted estimators
and unselected Test scores are not serialized. Arrays contain no Python objects;
pickle loading is disabled. JSON is finite and rejects duplicate keys. Zero
acceptance has `risk: null`; an all-reject threshold uses `threshold: null` with
`reject_all: true` instead of serializing negative infinity.

Reports copy run metadata and aggregate audited evidence into Markdown, JSON,
and PNG. Curated report introductions also contain editorial context, so a new
report can reproduce the numerical tables with shorter generated prose.
Curated reports can be read in a fresh checkout, but raw arrays are
ignored and must be regenerated before auditing. `knowwhen audit docs/results`
is therefore not a valid raw-run audit. No external archival deposit exists yet.
A public evidence release should archive a selected run with its exact source
and environment and link a persistent identifier here.

## Audit scope

The shared boundary requires a supported protocol and complete trial product,
consistent fingerprints, valid disjoint partitions, and aligned binary errors.
Ranking replay checks every required selector/candidate, the chosen Validation
minimum, all selected ranking metrics, and both fixed-threshold policies. Repair
replay also reconstructs Validation choices, availability, seeded tie orders,
sampling/matching orders, exact acceptance sets, and every sampled-label decision.

An audit does not refit the predictor, recover unselected ranking candidates,
prove which model generated the errors, or compare historical hashes with current
source. Those are separate reproduction/provenance checks. Secondary AUGRC is
computed by reporting and checked by report reproduction. A hash is a fingerprint,
not an independent signature. Saved-record consistency cannot establish absence
of all leakage, novelty, or generalization. The finite-batch proof additionally
requires the stated uniform whole-pair sampling design.

## Research chronology and retained artifacts

These paths identify locally retained runs, not files distributed in a fresh
checkout. Use the commands above to generate equivalent evidence under new paths.

| Local raw evidence                                           | Role                                             | Curated record                     |
| ------------------------------------------------------------ | ------------------------------------------------ | ---------------------------------- |
| `runs/main-initial`, `runs/main`                             | Original 100-fit study and initial reproduction  | `docs/results/`                    |
| `runs/extension`                                             | 140-fit locality/shrinkage extension             | `docs/extension-results/`          |
| `runs/cleanup-final`, `runs/repair-legacy-check`             | Earlier full ranking reproductions               | Verification below                 |
| `runs/repair-pilot1`                                         | 42-fit repair pilot, seeds 90–91                 | Protocol chronology                |
| `runs/repair-main1`                                          | 210-fit repair development, seeds 100–109        | `docs/repair-results/development/` |
| `runs/repair-newdata1`                                       | Interrupted after MAGIC by HTRU2 newline parsing | Failure retained in protocol       |
| `runs/repair-newdata2`                                       | Complete 90-fit new-dataset evaluation           | `docs/repair-results/new-data/`    |
| `runs/repair-development-final`, `runs/repair-newdata-final` | Earlier frozen-source repair reproductions       | Verification below                 |
| `runs/repair-power1`, `runs/repair-power3`                   | Original controlled study and four-method v2     | `docs/repair-results/power/`       |
| `runs/cleanup-power`, `runs/cleanup-comparison-*`            | Five-method v3 and binomial supplemental replay  | `docs/repair-results/binomial/`    |

Historical hashes describe historical source and are never rewritten to claim
that new code produced old evidence. The first extension's joblib physical-core
query warning and later captured environment warnings remain recorded. Native
numerical work is scoped to one thread; floating-point behavior may still vary
across hardware. Timings are descriptive, not a latency benchmark or test target.

Power evidence retains sampled joint counts and cumulative decisions in NPZ,
per-budget records and marginal Clopper–Pearson Monte Carlo intervals in JSON,
and script/source hashes. Supplemental `comparison.json` retains each matched
audit; compact summaries retain costs, risks, and conditional Hoeffding intervals.
Their metadata identifies the source run separately from the replay code.

## Verification record

All stages below were reviewed on 2026-09-09. Reproductions reuse observations;
they are software checks, not additional statistical evidence.

- The earlier ranking rewrite reproduced all 140 extension selector records and
  5,940 arrays exactly, along with summary and diagnostic JSON. Its environment,
  lint/type/tests, source/wheel builds, imports, links, and mathematical rendering
  passed at that stage.
- The repair implementation reproduced all 300 fitted scientific records and
  4,500 arrays exactly against its audited originals. The earlier controlled v2
  retained all v1 sampled counts and decisions. Its 51 tests and 235 rendered
  mathematical expressions passed before the present revision.

The implementation cleanup and binomial-comparator review passed:

- Locked environment synchronization, Ruff lint/format, ty with warnings treated
  as errors, and all 65 tests.
- All 440 fitted scientific records (140 ranking, 210 development repair, 90
  new-dataset repair) and 10,440 saved arrays exactly match their prior runs.
  The comparison excludes elapsed times and captured warnings; array dtypes,
  values, choices, and scientific metrics match. All three raw audits pass and
  their source/configuration/version fingerprints match the implementation.
- Rebuilt ranking summary/diagnostics, both repair summaries, and the 31-slope
  projection JSON exactly match curated evidence. Every earlier curated JSON
  and PNG remains byte-for-byte unchanged.
- All 60,000 supplemental histories preserve earlier decisions and satisfy
  exact-before-binomial-before-KL stopping. Controlled v3 preserves all 108,000
  sampled histories and earlier method decisions, with the same pointwise
  ordering at each look. These are matched replays, not new independent fits.
- All 22 Markdown files pass local-link, anchor, fence, footnote, and control
  character checks; 277 mathematical expressions parse with KaTeX 0.18.7.
  Rendering supplements separate review of assumptions and derivations.
- Source and wheel builds succeed. Every wheel module imports outside the
  checkout; CLI help and evidence imports load neither scikit-learn nor
  Matplotlib. This verifies package contents using the locked numerical
  environment, not a separate operating-system portability test.

Scientific review retains the failed matching hypothesis, small gains for strong
models, Letter's binomial-savings interval including zero, and the lack of an
established academic novelty claim.

The subsequent documentation review changed prose and navigation only. All 22
Markdown files passed link, anchor, fence, footnote, and control-character checks;
281 mathematical expressions parsed with KaTeX 0.18.7. All prior formulas,
1,105 numerical rows in the generated result tables, and every curated JSON/PNG
file were preserved. Commands and terminology were checked against the source.
The review did not rerun model fitting or software tests; their preceding
verification record remains the one reported above.
