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
Use the study seeds above in place of the default seeds 0–9. The power script
runs five certificates (v3). The comparison script replays the conditional KL
and binomial comparators on the fitted v1 study (supplement v2).
[Protocol and amendment chronology](repair-protocol.md)

### Budget allocation and offline retraining

The default allocation buys 112 history and 32 Validation labels, leaving
112 labels for Deployment. Reproduce the condition that proposed an exchange:

```sh
uv run knowwhen budget --dataset magic --seed 9200 --output runs/budget-example-magic
uv run knowwhen audit runs/budget-example-magic
```

Each case holds the condition, frozen plan, ordered purchases, decision,
comparison counts and prediction arrays. The audit refits from source data,
checks the predicted probabilities (absolute and relative tolerance 1e-12),
and verifies fitting IDs, acceptance masks, error counts and the stopping decision.

To regenerate the full table, the batch shares one Train fit per dataset and
split. The second command independently refits and checks the saved cases.

```sh
uv run python scripts/budget_comparison_study.py --root runs/budget-dev --report runs/budget.md
uv run python scripts/budget_comparison_study.py --root runs/budget-dev --report runs/budget-verified.md --verify-only
```

[All 22 conditions](results/budget.md)

## Evidence format

```text
<run>/manifest.json
<run>/<dataset>/<model>/<seed>/result.json
<run>/<dataset>/<model>/<seed>/predictions.npz
```

| Record     | Ranking study                                                                                             | Repair study                                                                                                      |
| ---------- | --------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------- |
| Manifest   | Protocol, grid, trial product, source digest, environment                                                 | Same provenance plus proposals, caps, coverages, looks, alpha, repetitions                                        |
| Trial JSON | Dataset fingerprint, split sizes, warnings/time/iterations, candidate AURCs, choices, metrics, thresholds | Fingerprint, splits, warnings/time, availability, frozen choices, batch gains, each algorithm's stopping decision |
| NPZ        | Split identities, binary errors, selected Validation/Test scores                                          | Split identities, errors, all Validation proposals, selected batch scores, tie/sampling/matching permutations     |

The local-noise logistic study also saves Test features for its mechanism plot. Fitted estimators
and unselected Test scores are not serialized. Arrays contain no Python objects;
pickle loading is disabled. JSON is finite and rejects duplicate keys. Zero
acceptance has `risk: null`; an all-reject policy stores `threshold: null`.

Reports render Markdown tables and PNG figures from the raw run. The combined
ranking and operating-point tables use the extension report, which contains
every original row. The paper's risk and mechanism figures use the original
report. The repair tables concatenate the development and new-data table rows
in that order. The two post-outcome comparators have separate outputs. The power and comparator scripts produce the full precision
intervals and per-repetition records locally. Historical report bundles and
their matching manifests are available together in Git at `fbee1be:docs/`.

## Audit scope

The shared boundary requires a supported protocol and complete trial product,
consistent fingerprints, valid disjoint partitions, and aligned binary errors.
Ranking replay checks every required selector/candidate, the chosen Validation
minimum, all selected ranking metrics, and both fixed-threshold policies.
For local-noise logistic trials it also checks that the mechanism plot has two
finite feature coordinates per Test example. Repair
replay also reconstructs Validation choices, availability, seeded tie orders,
sampling/matching orders, exact acceptance sets, and every sampled-label decision.

Ranking and repair audits start from saved errors and scores. Verifying the
fitted predictor or unselected ranking candidates requires a fresh fit. Report
reproduction checks the secondary AUGRC. Historical manifests identify the
source used for each run. The finite-batch guarantee also requires uniform
sampling of whole pairs without replacement.

## Verification record

The November 25 Python 3.15 verification reproduced 140 extension and 300
repair fits, including 10,440 saved arrays. Across 140 extension trials, 174
Trust thresholds on 95 trials differed from the historical Python 3.14 reports
by at most 6.72e-14. The accepted counts, risks and AURCs agreed. The comparison
does not isolate an individual dependency as the cause.

On November 30, fresh fits reproduced 100 original and 140 extension ranking
trials and 210 development and 90 new-data repair trials. All 13,760 retained
arrays matched in shape, dtype and value. Choices, metrics, warnings and audit
decisions agreed after excluding wall-clock durations and retired fields.

Report regeneration reproduced the published ranking, operating-point,
diagnostic and repair tables, 60,000 matched comparator audits, all 540
controlled power records and the 31 projection records. The budget study
reproduced every plan, purchase, decision and four-arm outcome in all 22
conditions. All 176 retained budget prediction, membership and fitting-ID
arrays matched the preceding run exactly.

The original twelve Project-KnowWhen conditions at `0e8c031` had also been
checked against the port. IDs, labels, predicted classes, rankings and acceptance
sets agreed. The maximum absolute difference in PCA coordinates was 1.59e-13
and in probabilities 7.77e-13.

The subsequent implementation review used `aaa1f59` as its same-environment
baseline. Fresh ranking fits reproduced all 9,260 arrays across the original
and extension runs, including their overlapping trials. Ranking tables and
the three ranking figures agreed cell by cell and pixel by pixel, respectively.
The extended diagnostics also report the prespecified win/tie/loss counts
against maximum probability. Comparison with the older archived JSON showed
the Trust threshold differences described above and one joblib CPU-detection
warning on Digits/logistic, seed 0.

For repair, the review regenerated the 300 baseline fits from that commit.
Replay of their saved Validation scores and audit orders reproduced all 600
coverage-specific choices and 120,000 matched or randomly paired audits.
All 360 published table rows and 60,000 supplemental matched audit records
agreed. Running the 22 budget conditions with both implementations reproduced
all 176 arrays and all plans, purchases and decisions.
