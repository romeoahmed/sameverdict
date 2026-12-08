# Controlled policy updates

Six frozen populations each contain 24 singleton disagreements and 24 exchanges.
A whole-policy census costs 72 labels. On 128 matched ranks, the directional
sign test gained power when the exchange layer supplied repeated positive signs.
The symmetric likelihood used long runs of zeros more effectively in the
shared-led sparse case. A single prespecified terminal test remained competitive
with both. [Frozen design](controlled-design.md) · [All 342 cells](results/controlled.csv)

## Holding the acquisition stream fixed

These entries count whole-policy approvals out of 128. At budget 16 every method
in the table receives the same pooled order. At 36 and 55 every method receives
the singleton census followed by the same exchange order. Early stopping and
look-specific thresholds can change which portion is purchased.

| Budget | Population | Doubling | Doubling + final | Terminal only | Symmetric anytime | Directional anytime |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 16 | Sparse, shared-led | 3 | 3 | 3 | 0 | 0 |
| 16 | Sparse, exchange-led | 3 | 3 | 3 | 0 | 0 |
| 16 | Strong | 122 | 122 | 122 | 0 | 10 |
| 16 | Moderate | 20 | 20 | 20 | 0 | 1 |
| 36 | Sparse, shared-led | 0 | 0 | 0 | 0 | 0 |
| 36 | Sparse, exchange-led | 0 | 9 | 9 | 0 | 0 |
| 36 | Strong | 0 | 128 | 128 | 128 | 128 |
| 36 | Moderate | 0 | 36 | 36 | 0 | 4 |
| 55 | Sparse, shared-led | 0 | 25 | 58 | 52 | 25 |
| 55 | Sparse, exchange-led | 30 | 112 | 112 | 6 | 84 |
| 55 | Strong | 128 | 128 | 128 | 128 | 128 |
| 55 | Moderate | 44 | 98 | 117 | 57 | 60 |

After the 24-label singleton census, budget 36 buys six exchanges. The old
doubling rule has no statistical look there. At budget 55 the final look
uses 15 exchanges. On the moderate population, adding that look to doubling
raised approvals from 44 to 98. Reserving the full level for that single
look produced 117 approvals and 10.97 mean corrections at 54 labels.
Directional anytime produced 60 approvals and 5.62 mean corrections at
51.28 labels. Under strong improvement, both always approved, and the
directional procedure cost 30.72 labels on average against 54 at terminal.

The sparse populations have the same whole gain of nine. At budget 55 the
exchange-led case gave 78 paired directional-only approvals and zero
symmetric-only approvals; exchanging the two layer histograms gave zero and
27 respectively. At the final look with five positive exchanges and ten zeros
in the exchange-led case, only directional evidence passed. With one positive
exchange and 14 zeros in the shared-led case, only symmetric evidence passed.
These are reproducible count configurations. A neutral bet on zeros uses them
to shrink the feasible population and forgoes the symmetric likelihood's
evidence about their observed frequency.

## Holding the directional test fixed

The four columns give approvals out of 128. The last column is a separate
fixed-stratum terminal benchmark with preallocated purchases and its own test.

| Budget | Population | Shared first | Proportional | Variance | Information | Fixed-stratum benchmark |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 16 | Sparse, shared-led | 0 | 0 | 0 | 0 | 0 |
| 16 | Sparse, exchange-led | 0 | 0 | 0 | 0 | 0 |
| 16 | Strong | 0 | 38 | 35 | 0 | 43 |
| 16 | Moderate | 0 | 1 | 0 | 0 | 0 |
| 36 | Sparse, shared-led | 0 | 0 | 0 | 0 | 0 |
| 36 | Sparse, exchange-led | 0 | 0 | 0 | 0 | 0 |
| 36 | Strong | 128 | 128 | 128 | 128 | 128 |
| 36 | Moderate | 4 | 12 | 19 | 18 | 24 |
| 55 | Sparse, shared-led | 25 | 53 | 25 | 34 | 52 |
| 55 | Sparse, exchange-led | 84 | 81 | 91 | 94 | 72 |
| 55 | Strong | 128 | 128 | 128 | 128 | 128 |
| 55 | Moderate | 60 | 60 | 65 | 64 | 84 |

At budget 55 the information allocation gained ten approvals over variance
and lost one on matched shared-led sparse trials. On exchange-led trials
the corresponding counts were seven and four. On moderate trials they were
three and four. At budget 16 it lost all 38 ranks where proportional
allocation approved the strong change. At 36 both always approved that
change; variance purchased 20.09 labels on average and information 21.04.
The gain per label of a one-step allocation proxy can depend substantially
on the remaining horizon.

## Errors under opposing strata

The two opposing populations have total gain zero. At budget 16 the
nonrandomized pooled terminal test has exact error probabilities
1859443/39856141 (4.6654%) with positive singletons and 3971/165722
(2.3962%) with positive exchanges. The corresponding sampled counts were
six and five. Both are below the prespecified 5% in the exact calculation.
All stratified whole-policy rules had zero error on these two populations,
including the two anytime rules under pooled purchases. For a true
deterministic stratum its observed sign has null probability one; sampling
additional same-layer IDs adds no evidence against that particular null.
The preallocated test also had zero error here. These are conditional sizes
for the two registered nulls. The general bound is proved in the
[theory](theory.md).

## Which policy was deployed

At 55 labels in the moderate population, proportional directional auditing
switched the whole policy on 60 ranks (mean gain 5.62, cost 49.44).
A fixed prefix census corrected seven errors at cost 55 on every rank.
Selecting the earliest best completed prefix yielded the same gain. The
three-prefix simultaneous family, applied to the proportional audit at
1/60 per incomplete prefix, certified none on these ranks at the same
49.44 mean cost. In the sparse exchange-led population the corresponding
mean gains were 5.70 for the whole switch, nine for either censused prefix
and 1.48 for family selection. Whole switches, ordered partial changes,
and label-selected hybrids therefore have different attainable effects.
The deterministic prefix comparisons describe the registered ordering.

At full budget all whole-policy certificates took the census and exactly
recovered each true decision. On the shared-positive opposing population
the optimal **completed prefix** still gained one because its first shared
change was beneficial. On the sparse exchange-led population the best
completed prefix gained ten, while the full update gained nine. These
hybrids explicitly use purchased deployment outcomes. Holding the baseline
costs zero and corrects zero. Unconditional switching costs zero audit
labels, realizes the entire population gain, and switches on both zero-gain
populations.

## Reproduction and interpretation

From the repository root, choose an unused destination and run:

```sh
uv sync --locked
uv run python -m experiments.controlled runs/controlled
cmp runs/controlled/cells.csv docs/results/controlled.csv
```

The design and original runner were committed at `cc17463` before measurement.
Two executions with different worker counts produced byte-identical cell and
per-rank output. The first registered rank of every stochastic cell and every
fixed/best prefix result passed independent replay. The evaluator checked the
policy-error difference directly. In the cell file, divide the integer
approval, false deployment, label or correction total by `trials` to recover
the reported rate or mean. `exact_null_error` is populated for every
whole-policy null cell, including the descriptive direct-switch control.

All comparisons reuse the ranks within each population. A marginal
Monte Carlo standard error for an estimated rate is at most 0.045.
The matched counts above show which ranks changed decisions. Frequencies
on these six fixed populations describe audit-order uncertainty. They do
not identify the frequency of any regime under geographic shift.
