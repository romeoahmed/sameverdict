# Auditing policy switches across US states and sensor periods

The pooled sign audit approved more beneficial equal-coverage switches than
the two-stratum directional audit in **both** datasets. The difference was
5.43 percentage points on ACS income and 34.13 points on UCI sensor drift.
Only the sensor interval excluded zero. On both datasets, waiting for a
single pooled endpoint approved more beneficial switches and cost more
labels on average. With unequal coverage, the choice of stopping rule had
a different consequence in each study.

The 128 directional designs produced 384 candidate–budget cells. Of these,
320 qualified for the primary analysis and 64 could fund a census. No design
met the eight-label diagnostic's requirement of 9–24 informative IDs.

| Dataset | Primary equal cells (+ / tie / −) | Primary unequal cells (+ / tie / −) | Census-funded cells |
| --- | ---: | ---: | ---: |
| ACS income | 17 / 4 / 17 | 80 / 0 / 80 | 42 |
| UCI sensor drift | 22 / 0 / 22 | 39 / 0 / 39 | 22 |

Each candidate pair was registered in both directions. Reversing the switch
negates its gain, so the positive and negative cell counts match.

## 1. Does the pooled sign result replicate?

The signed replication criterion was a positive difference in both
datasets. It was met descriptively. On the 17 beneficial ACS cells,
`pooled-sign` approved 22.44% of trials, `directional` 17.00% and the
pooled endpoint 29.99%. On the 22 beneficial sensor cells the corresponding
rates were 69.58%, 35.45% and 80.12%. All three methods used ID matching
and the same offered units.

| Dataset | Pooled sign minus comparator | Approval difference on beneficial cells, pp [95%] | Sign only / comparator only on beneficial cells | Label difference on all primary equal cells [95%] |
| --- | --- | ---: | ---: | ---: |
| ACS | Directional | +5.43 [−6.57, +17.44] | 484 / 11 | −1.40 [−16.76, +13.97] |
| ACS | Pooled endpoint | −7.55 [−19.55, +4.46] | 118 / 775 | −2.94 [−18.30, +12.43] |
| UCI | Directional | +34.13 [+22.12, +46.13] | 3,845 / 1 | −10.03 [−25.40, +5.33] |
| UCI | Pooled endpoint | −10.55 [−22.55, +1.46] | 83 / 1,271 | −15.83 [−31.19, −0.46] |

The pooled-sign advantage over directional varied by domain. In state order
FL, NY, OH and WA it was +2.81, +5.76, +1.66 and +8.66 points. In sensor
periods 6 through 10 it was +0.83, +25.88, +31.45, +59.18 and +53.39
points. The small difference in period 6 is obscured by the dataset mean.
[Domain contrasts and intervals](results/v03-pairs.csv)

The default paired `terminal` approved 28.80% of beneficial ACS trials and
71.60% of beneficial sensor trials. It bought 60.21 and 69.27 labels per
primary equal-coverage decision, respectively. The rate-aware two-stratum
control, with its frozen 3/4 sign weight, approved 15.38% and 46.66%, at
58.77 and 61.07 labels. These comparisons retain each method's prescribed
acquisition rule.

## 2. Does difficulty matching improve decisions?

The variance prediction for paired estimates depends on the covariance of
the two endpoint errors. Ordering by source-model difficulty did not
consistently produce positive covariance on deployment rows. The table
counts each forward batch once. Its reverse uses the same paired losses
in reverse order. Covariances use denominator $r-1$.

| Dataset | Mean covariance, ID / difficulty / random | Batches with positive difficulty covariance | Beneficial approval, paired sign, ID / difficulty / random | Beneficial approval, individual anytime |
| --- | ---: | ---: | ---: | ---: |
| ACS | +0.0070 / −0.0105 / −0.0116 | 2/8 | 22.44% / 22.44% / 22.32% | 23.99% |
| UCI | −0.0181 / −0.0104 / +0.0072 | 3/8 | 69.58% / 69.66% / 71.16% | 67.53% |

Difficulty and ID matching had identical aggregate beneficial approvals on
ACS, with 559 decisions unique to each. On UCI, difficulty had 607 unique
approvals and ID had 598. Across all primary cells the change from ID to
difficulty saved 0.04 labels on ACS and 0.12 on UCI. Evidence for a
practical advantage of difficulty matching was weak.

The comparison with individual purchases also depended on the test.
At the fixed endpoint, ID pairing exceeded individual terminal approval
on beneficial cells by 3.17 points on ACS [−8.83, +15.18] and 18.38 points
on UCI [+6.37, +30.38]. With anytime decisions the ID-paired differences
were −1.55 points on ACS and +2.04 on UCI. Each paired–individual comparison
changes the sampling unit, its price and the test. The covariance formula
predicts the variance of an estimator at a specified allocation. Approval
also depends on the certificate and the stopping boundary.
[Matching derivation](policy-loss.md#pair-matching-at-equal-coverage)

## 3. What happens when coverage changes?

Individual anytime and terminal audits saw the same offered IDs. On ACS,
stopping early reduced cost and approved fewer improvements. On UCI,
anytime used substantially fewer labels and its observed approval rate
on beneficial cells was slightly higher.

| Dataset | Beneficial approval, anytime / terminal | Paired difference, pp [95%] | Mean labels saved, beneficial / harmful | Mean labels saved over all primary unequal cells [95%] |
| --- | ---: | ---: | ---: | ---: |
| ACS | 37.17% / 44.26% | −7.08 [−19.09, +4.92] | 14.16 / 2.30 | 8.23 [−7.14, +23.59] |
| UCI | 94.09% / 92.74% | +1.34 [−10.66, +13.35] | 47.62 / 7.60 | 27.61 [+12.25, +42.98] |

On beneficial ACS trials there were 857 anytime-only and 3,759
terminal-only approvals. On beneficial sensor trials there were 510 and
242. On harmful ACS trials the two methods made 187 and 64 false approvals
out of 40,960 each. Exact early retention saved 85,964 labels in 6,376 of
the harmful anytime trials. On UCI both methods retained all 19,968 harmful
proposals. Exact early retention saved 151,801 labels in 6,306 trials.
Mean realized gain on beneficial cells was 0.01056 versus 0.01241 loss
units per person on ACS and 0.14190 versus 0.13893 per sensor measurement.

Expanding acceptance from 65% to 85% worsened ordinary zero–one loss in
every batch for both the LR-to-RF switch and the RF threshold change.
With asymmetric income costs, the RF expansion improved three ACS batches
while the LR-to-RF expansion still worsened all eight. The threshold-only
change had exact two-point support under ordinary loss. Under asymmetric
loss it had heterogeneous widths. The [coverage table](results/v03-coverage.csv)
puts the two candidates side by side, including cells where only one could
fund a census. Their accepted sets differ, so this comparison cannot
identify a model effect at fixed membership.

## Census funding, ties and unsuccessful audits

All audited methods returned the exact decision on the 64 census-funded
cells, including both funded ACS tie cells. In individual audits the exact
range of the final total sometimes determined its sign before the last
purchase. The shared sequence makes those label savings directly measurable.

| Dataset and funded family | Cells | Terminal labels | Anytime labels | Mean labels saved |
| --- | ---: | ---: | ---: | ---: |
| ACS equal | 10 | 122.20 | 114.21 | 7.99 |
| ACS unequal | 32 | 103.00 | 82.84 | 20.16 |
| UCI equal | 4 | 96.50 | 54.23 | 42.27 |
| UCI unequal | 18 | 92.00 | 37.20 | 54.80 |

Across the full audited method grid on nonpositive cells, ACS recorded
748 false approvals in 250,368 trials and UCI recorded 20 in 184,320.
The largest individual cell counts were 13/512 and 2/512, respectively.
Seven beneficial primary method cells on ACS and ten on UCI had zero
approvals. These counts retain repeated use of each batch and exclude the
unconditional switch control. The registered error guarantee is per
frozen decision. An empirical average across dependent methods and
directions does not establish that guarantee.

## Post-reveal exploratory analysis

We selected Florida batch 0 after observing the reversal under asymmetric
loss. Raising RF coverage from 65% to 85% added 103 acceptances and saved
103/4 units of rejection loss. Among those additions there were 20 false
positives and 19 false negatives. The ordinary classification cost was 39,
giving a total gain of −53/4. Discounting each false positive to one third
reduced that cost to 77/3 and produced a gain of only +1/12, or +1/6,144 per
batch member. With budget 64 the anytime and terminal audits certified this
small improvement on 13 and 10 of 512 ranks. At budget 128 both approved on
all ranks. This example explains how a switch can change sign even while
both policies and all accepted IDs stay fixed.

## Populations, loss and verification

Before releasing labels, the evaluator checked seven original archives and
sixteen consumed members, refitted both source models and matched all 69
screen files byte for byte before decoding the selected outcomes. ACS used
4,096 working individuals, one per eligible household, in four held-out
states. The gas study used 3,836 measurements in five later periods on one
apparatus. Each dataset supplied eight batches.
[Protocol](protocol-v0.3.md) · [Design seal](results/v03-seal.json) ·
[Eligibility](results/v03-screen.csv)

Gain is incumbent loss minus challenger loss, divided by **all rows in the
batch**. Retained policies realize zero gain. An erroneous switch realizes
the negative gain. Missed gain counts beneficial switches declined. The
acceptance sets came from source-trained LR and RF models. Equal-coverage
comparisons used 80% acceptance. The two changes from 65% to 85% and their
reverses used a rejection price of 1/4. Under the ACS asymmetric loss a
missed positive costs one and a false positive costs one third. Every
directional design passed direct whole-batch accounting and a difference
census. At equal coverage all three matchings gave the same census gain.

Every audited method had a fresh ledger in a spawned `AuditWorker`.
The evaluator supplied only complete purchased units. It archived all
835,584 ordered purchase transcripts locally and verified the first
eligible stop for each. A second pass reconstructed each archived result,
checked its offered prefix against the registered decoder and replayed it
through the public verifier. Equal-size draw domains share a rank. Paired
and individual designs use their respective decoders. The default paired
terminal method can purchase shared disagreements first, and a funded
paired census uses fixed order.

All aggregates weight candidate–budget cells equally within dataset.
All label costs include retentions. Individual cell approval intervals are
two-sided 95% Clopper–Pearson intervals. For paired contrasts we average
the cell differences within each repetition. The pointwise 95% Hoeffding
interval uses 512 repetitions and the registered range of the contrast.
These intervals describe random draw schedules under the protocol's ideal
randomization model. Domains, reverse directions and budgets reuse rows.
None supplies an independent estimate of performance on future populations.

## Tables and reproduction

- [Baselines](results/v03-baseline.csv) give exact whole-batch and mean
  losses, coverages, accepted errors, gains and paired-error covariances.
- [Method cells](results/v03-cells.csv) include both zero-cost controls,
  every audited method and all three budgets. [Group means](results/v03-groups.csv)
  keep eligible and census-funded cells separate and retain the sign of
  the gain. An absent sign group contains no cells.
- [Paired contrasts](results/v03-pairs.csv) give differences A minus B,
  counts of A-only and B-only approvals and intervals. A negative cost
  difference means A bought fewer labels. Rows with empty candidate
  fields aggregate cells within a dataset or target domain.
- [Coverage changes](results/v03-coverage.csv) align the threshold-only and
  cross-model switches on the same batch, loss, direction, budget and method.
  Each switch changes its own set of accepted rows.

The protocol and methods were frozen at `b80a728`, the designs and master
key at `ab7cfd8`, and the original reveal and tables at `383a790`.
The `v0.3.0` commands below reproduce those records from their SHA-256
digests. A copy of the repository source, including `docs/` and
`experiments/`, is sufficient without Git history.

From the repository root, use the locked Python 3.15 experiment environment.
Keep the archives, reconstructed seal, evaluator inputs and transcripts local.
The two screen directories and output directories below must be fresh.

```sh
uv sync --locked --group experiments
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
uv run --locked --group experiments python -m experiments.prospective acquire data/v03
uv run --locked --group experiments python -m experiments.prospective screen data/v03 runs/screen
uv run --locked --group experiments python -m experiments.prospective screen data/v03 runs/refit
uv run --locked python -m experiments.prospective.reveal data/v03 runs/screen runs/refit runs/field-v03 --restore-seal
uv run --locked python -m experiments.prospective.audit run runs/field-v03 --jobs 10
uv run --locked python -m experiments.prospective.audit replay runs/field-v03 runs/replayed-v03 --jobs 10
uv run --locked python -m experiments.prospective.results runs/field-v03/verified runs/field-v03/baseline.csv runs/tables-v03
uv run --locked python -m experiments.prospective.results runs/replayed-v03 runs/field-v03/baseline.csv runs/replayed-tables-v03
diff -qr runs/tables-v03 runs/replayed-tables-v03
for table in runs/tables-v03/*.csv; do cmp "$table" "docs/results/${table##*/}"; done
```

With the original archives, screen and private seal present, skip acquisition,
refit into a fresh directory and omit `--restore-seal`. Restoration uses the
published master key. It checks every reconstructed digest before reveal.
