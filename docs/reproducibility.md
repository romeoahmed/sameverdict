# Reproducibility and evidence

Use Python 3.15 and `uv sync --locked` from the repository root. Dataset downloads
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

### Budget allocation and offline retraining

Fit a single condition, audit it and open the generated `index.html` to
inspect the proposal and each purchased pair.

```sh
uv run knowwhen budget --dataset magic --seed 9200 --output runs/budget-example-magic
uv run knowwhen audit runs/budget-example-magic
uv run python -m knowwhen.budget_replay runs/budget-example-magic/trial --output runs/example-pages
```

The default budget allows 112 history, 32 Validation and 112 Deployment
labels. Add `--export-packet` when fitting to save the selection inputs in
`packet/input_B.npz`. The packet includes only the purchased history and
Validation labels. The split cache also holds the private Deployment labels.

To reproduce all 22 conditions and regenerate the table from an existing run:

```sh
uv run python scripts/budget_comparison_study.py --root runs/budget-dev --report runs/budget-report
uv run python scripts/budget_comparison_study.py --root runs/budget-dev --report runs/budget-replay-report --verify-only
```

The batch shares 12 fixed fits across conditions. Both `--verify-only` and
`knowwhen audit` on an individual case use the saved fixed predictions and
refit the two retraining arms. Replay checks the proposal, purchases,
stopping decision, fitting IDs, acceptance masks and error counts. Floating
prediction arrays use absolute and relative tolerances of 1e-12.
[Budget results](budget-results/README.md)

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

Ranking and repair audits do not refit the predictor, recover unselected ranking candidates,
prove which model generated the errors, or compare historical hashes with current
source. Those are separate reproduction/provenance checks. Secondary AUGRC is
computed by reporting and checked by report reproduction. A hash is a fingerprint,
not an independent signature. Saved-record consistency cannot establish absence
of all leakage, novelty, or generalization. The finite-batch proof additionally
requires the stated uniform whole-pair sampling design.

## Verification record

In September 2026, reruns reproduced the 140 ranking and 300 repair trial
records and 10,440 arrays, excluding elapsed times and captured warnings from
the record comparison. Later comparator analyses reused the saved audit orders.
The [repair protocol](repair-protocol.md) dates the pilot, interrupted new-data
run, and post-outcome amendments. The controlled study stores sampled joint
counts and cumulative decisions in NPZ and marginal Monte Carlo intervals in
JSON. The supplemental replay identifies both the fitted run and the replay
code in its manifest.

### Python 3.15 reproduction, 2026-11-25

The comparison used Python 3.15.2 and the same locked dependencies for both
the source at `7abb64e` and the implementation identified in each new run
manifest. In separate fresh runs, all 140 extension ranking trials and all 300 repair trials matched across
implementations. All 10,440 NPZ members matched in shape, dtype and value.
Trial JSON matched including warnings, candidate choices, metrics, policies
and stopping decisions after excluding elapsed time. The original ranking CLI
also reproduced its 100 overlapping trials against the corresponding extension
results (3,660 shared arrays). Reports audited all four final runs.

Comparison with the historical Python 3.14 reports gave the same ranking and
repair summaries, extension diagnostics and operating-point table values.
Across the 140 extension trials, 174 Trust thresholds in 95 trials differed
from their historical values by at most 6.72e-14. Both implementations on the
current stack agreed exactly on those thresholds. Validation and Test accepted
counts, risks and AURCs agreed with the historical reports. This comparison
does not isolate an individual dependency as the cause of the numerical drift.

The two supplemental replays covered 60,000 matched audits and reproduced the
curated binomial-comparison summaries. The controlled power study reproduced
all 36 count and decision arrays against the earlier source and all 540
historical per-budget records. The 31 projection records also matched.

Both uv 0.13.10 and an isolated PEP 517 build with the declared 0.12.x backend
produced source and wheel distributions. Their wheels contained identical
package code and entry points. All 16 modules imported from the installed wheel
outside the checkout, where the CLI also ran.

Replay of all 300 saved repair trials reproduced the recorded Validation
choices, stopping decisions and batch outcomes. The audit checks endpoint
uniqueness and baseline membership before reading labels, then counts each
newly sampled pair once per matching and repetition. A separate regression
case checks exact binary error counts on float16 inputs. The 140 ranking
trials and the separate 100-trial original run also passed replay.

### Budget development verification, 2026-11-30

A fresh run of all 22 conditions reproduced the 784 cached and comparison
arrays in shape, dtype and value. All 32 purchased pairs, stopping decisions,
accepted risks, full-batch risks and paired contrasts agreed with the archived
run. Replaying the archive and fitting from scratch both regenerated the
curated `trials.json` byte for byte.

Across the twelve original Project-KnowWhen conditions at `0e8c031`, Python
3.15 reproduced every released ID, label, raw feature, predicted class, tie key,
Validation choice and acceptance set. Maximum absolute differences in PCA
coordinates and probabilities were at most 1.59e-13 and 7.77e-13 on Digits,
and 4.27e-14 and 2.78e-15 on MAGIC.

The shared classifier pipeline also reproduced all 36 arrays of the historical
Digits ranking trial (logistic, seed 0) and all 15 arrays of the repair trial
(logistic, seed 100). Only elapsed times and the ranking trial's CPU-detection
warning differed in their JSON records.
