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
uv run python scripts/projection_check.py --output runs/projection.png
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

### Exchange size comparison

Generate the 20 paired comparisons in a fresh directory:

```sh
uv run python scripts/budget_comparison_study.py --exchange-size --root runs/exchange-size --report runs/exchange-size.md
```

Replay both audits for MAGIC split 9310 from the generated case:

```sh
uv run knowwhen audit runs/exchange-size/magic_9310_256_50
```

To verify all 20 cases and regenerate the per-split table:

```sh
uv run python scripts/budget_comparison_study.py --exchange-size --verify-only --root runs/exchange-size --report runs/exchange-verified.md
```

Each case stores one ordered proposal. The cap retains the last 56 outgoing
and first 56 incoming IDs, or all IDs when fewer pairs are available. The
`capped/` subdirectory holds that arm's purchases and stopping decision.

To recount C's saved MAGIC 9310 case from the study at `1221635`, extract
the evidence from `d9af30b` into a fresh directory. The calculation joins
source labels to the Deployment IDs in `predictions.npz`, applies each
`decision.json` to the IDs from `plan.json`, and counts the labels in each
`queries.json`. Each refit uses its own probability array and acceptance mask.

```sh
mkdir -p runs/recorded-magic-9310
git archive --format=tar --output=runs/recorded-magic-9310/case.tar d9af30b:runs/magic_9310_256_50
tar -xf runs/recorded-magic-9310/case.tar -C runs/recorded-magic-9310
uv run python scripts/recount_exchange.py runs/recorded-magic-9310
```

Run the same calculation on the 20 generated cases to print the per-split
counts and the four dataset means, including splits with zero purchases at
audit. Compare these outputs with the published results after the recount.

```sh
uv run python scripts/recount_exchange.py runs/exchange-size
```

[Design](budget-protocol.md#exchange-size-at-a-fixed-audit-budget) · [Results](research-direction.md#12-can-the-audit-afford-the-proposed-exchange)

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
in that order. The power and comparator scripts produce full-precision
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

The November 30 Python 3.15 runs reproduced 100 original ranking, 140 extension
and 300 repair fits. All 13,760 retained arrays matched in shape, dtype and
value. Choices, metrics and audit decisions agreed. Against the historical
Python 3.14 reports, 174 Trust thresholds on 95 extension trials differed
by at most $6.72\times10^{-14}$, with identical accepted counts, risks and
AURCs. One Digits/logistic fit also differed in its CPU-detection warning.

Same-environment replay against `aaa1f59` reproduced all 9,260 ranking arrays
and the three ranking figures pixel for pixel. For repair, the 600
coverage-specific choices, 120,000 audits and 360 published table rows agreed.
The supplemental checks reproduced 60,000 matched comparator records, 540
controlled power records and 31 projection records.

On December 1, fresh fits and replay of the saved trials agreed for all 22
budget conditions and 20 paired exchange-size conditions. All 336 arrays
matched in shape, dtype and value. The frozen selections, purchases, decisions,
error counts and per-split report rows agreed throughout.
