# Certifying fixed-batch replacements with fewer labels

The useful result is a finite-population audit for an already frozen candidate
acceptance set, with exact preservation of the accepted count. It can certify
substantial improvements before querying all replacement labels. It does not
make an unhelpful proposal helpful, certify future inputs, or establish a new
general-purpose selective classifier.

The [protocol](../repair-protocol.md) records the pre-pilot design and subsequent
amendments. The [theory note](../repair-theory.md) proves validity, distinguishes
matching variance from test power, and gives a rare-improvement budget bound.
Classical sign testing, finite-population sampling, and active model comparison
are acknowledged directly. Academic novelty remains unestablished.

## Evidence and main outcomes

| Evidence                 | Design                                                                          | Read                                                                                                   |
| ------------------------ | ------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------ |
| Development              | Seven existing datasets, three classifiers, ten new splits: 210 fits            | [Full table](development/README.md), [JSON](development/summary.json)                                  |
| New datasets             | MAGIC, HTRU2, Letter; same frozen rules, three classifiers, ten splits: 90 fits | [Full table](new-data/README.md), [JSON](new-data/summary.json)                                        |
| Controlled populations   | 18 fixed joint-error populations; 108,000 audit permutations                    | [Power figure](power/power.png), [counts and intervals](power/power.json)                              |
| Conditional KL amendment | Same fitted proposals and matched audit permutations; conditional KL bound      | [Development](development/conditional-summary.json), [new datasets](new-data/conditional-summary.json) |

The subsequent [binomial comparator review](binomial/README.md) isolates
finite-population information more closely; its smaller savings are the current
interpretation. The four-method evidence remains the earlier research stage.

Each fitted trial has 100 conditional audit randomizations per matching variant.
They are not extra independent classifier fits. Repeated dataset splits overlap.
The 42-fit pilot and interrupted new-data loader run are development records,
excluded from these main-study counts.

At 80% acceptance, the new-dataset results include:

| Dataset / classifier | Baseline risk | Risk after audit | Mean labels: exact paired | Binomial | Conditional KL | Full replacement census |
| -------------------- | ------------: | ---------------: | ------------------------: | -------: | -------------: | ----------------------: |
| Letter / logistic    |       0.15540 |          0.12294 |                     130.8 |    146.8 |          186.1 |                   491.2 |
| MAGIC / logistic     |       0.14947 |          0.13161 |                     172.2 |    195.0 |          239.6 |                   348.2 |
| HTRU2 / logistic     |       0.00568 |          0.00540 |                     180.2 |    180.2 |          180.2 |                   180.2 |
| Letter / histogram   |       0.00237 |          0.00237 |                      42.0 |     42.0 |           42.0 |                    42.0 |

Risk after audit uses the proposed set if approved and the baseline otherwise.
Risks average fitted splits and their audit randomizations. All three conditional
tests retain the same mean improvement in these examples. Exact certification
uses 10.9% fewer labels than binomial on Letter/logistic and 11.7% fewer on
MAGIC/logistic. Against the looser KL bound the earlier savings were about 30%
and 28%. The stronger comparator explains much of that apparent advantage.

Conservative conditional 95% Hoeffding intervals for savings over binomial are
16.03 [0.00, 37.64] labels on Letter and 22.76 [7.55, 37.98] on MAGIC.
Letter's interval does not exclude zero. Against KL they remain 55.30
[33.69, 76.90] and 67.34 [52.13, 82.55]. These intervals condition on all fitted
batches and quantify audit-randomization uncertainty only. They are neither
data-generalization intervals nor simultaneous coverage of the whole table.
At 90% acceptance, Letter/logistic and MAGIC/logistic risk reductions remain
0.01484 and 0.01172.

Reference and Validation costs are additional: Letter uses 3,733 and 2,800
labels; MAGIC uses 3,781 and 2,836. The reported audit savings are incremental
certification costs after fitting and selection, not total training-label savings.
Queried examples remain in the target batch; their annotations do not overwrite
the frozen classifier's predictions.

The stronger classifiers sharply limit the opportunity. HTRU2 starts near zero
risk, and Letter/histogram has no improvement at 80% acceptance. Most gains for
MLP and histogram models on these new datasets are small and require almost
the complete difference census. A claim of broad advantage for modern strong
classifiers is unsupported. Extending to a large neural model or LLM would not
resolve that limitation without a new demonstrated source of repairable error.

## What the controlled experiment isolates

In the 512-pair `gain_sparse` and `gain_dense` populations, both marginal error
totals and total improvement are identical. Only their joint coupling changes.
By half the pair budget, the exact test adopts with probabilities 1.000 and
0.873, respectively. Expected total query counts are 159.1 and 423.3 labels.
This demonstrates the role of discordance in this controlled design.

The closer classical conditional KL bound also needs 159.1 labels in the sparse
case. The apparent sparse-case improvement over separate intervals is therefore
already explained by classical conditioning. In the dense case it needs 671.8
labels, and half-budget adoption probability is 0.4055 versus 0.873 for the
exact test. Their 95% binomial Monte Carlo intervals are retained in the JSON.
That v2 comparison combined tail sharpness with finite-population information.
The later binomial comparator needs 489.1 labels and reaches 0.7190 half-budget
power in the dense case, isolating a smaller 13.5% finite-population label saving.
Sparse and rare-gain cases show no additional saving over binomial. See the
[five-method evidence](binomial/README.md) for all populations and intervals.

The largest observed cumulative null rejection rate among the original three
controlled methods is reported in the complete numeric evidence, with exact
Monte Carlo intervals. The 512-pair dense null gives 0.0126 for the paired test,
below its predeclared 0.05 family budget. The proof supplies the guarantee;
successful simulations alone would not establish it.

![Controlled certificate power](power/power.png)

## Reading the complete tables

- **Coverage:** nominal acceptance fraction. The integer accepted count is fixed
  and identical for baseline and replacement within each batch.
- **Unguarded delta:** proposed risk minus baseline risk before certification.
  **Guarded delta:** risk after the audit decision minus baseline risk. Retaining
  the baseline contributes zero; negative values indicate improvement.
- **Audit labels:** mean labels queried, including audits that do not approve a
  replacement. Train, Reference, and Validation label costs are additional.
- **Early cert.:** fraction of all audits that approve before querying every
  replacement pair. This is not the fraction among approvals alone.
- **False / null:** erroneous approvals / audits of non-improving proposals.
  Zero-size replacements are included in the denominator.

Matching is by challenger score (`matched`) or a random permutation (`random`).
Certificates are the exact conditional test (`paired`), separate hypergeometric
error-total bounds (`separate`), and a Hoeffding–Serfling bound (`serfling`).
Every variant preserves accepted count and receives its own error budget.

Risk changes and label costs first average audit repetitions within a fitted
trial, then average trials. Repetitions describe sampling uncertainty on fixed
batches; overlapping splits are not independent replications. The guarantee
concerns the fixed batch under the stated audit design. A full replacement
census establishes its gain exactly.

## Failure cases and limits retained

- Harmful Validation-selected proposals occur. The matched exact method makes
  one false adoption among 22,500 development null audits and one among 9,100
  new-dataset null audits. Those denominators include zero-size replacements
  and repeated audits of the same fitted batch. They must not be interpreted as
  independent evidence for an extremely small population failure rate.
- The procedure permits errors with controlled probability. It does not offer
  deterministic safety before a census. Null false adoptions that occur early
  remain counted even if a later census would reject the proposal.
- Score matching has no persuasive empirical advantage over random matching.
  Aggregate mean label costs differ by less than 0.4% in each study. The oracle
  rearrangement result is retained as an explanation, not a successful learned
  matching algorithm.
- Small or absent improvements often consume the full census. This cost is
  visible in all tables. Certifying a one-error improvement cheaply is limited
  even for ideal tests under uniform sampling, as the coupling bound explains.
- LoRe and Delta-KNN are documented score adaptations under shared PCA geometry
  and reference budgets. This is not a reproduction of their complete published
  benchmark protocols, and no superiority to their published systems is claimed.

## Research assessment

The evidence supports a compact and auditable way to buy a batch-level
certificate for some useful replacements. The mathematical contribution within
this repository is a complete argument linking equal coverage, conditional
discordance inference, repeated-look error allocation, and label cost. The
empirical contribution is a reproducible separation of proposal quality,
classical conditioning, finite-population testing, and census-only gains.

The result has bounded applicability and uses established statistical ideas.
Label-efficient model comparison and finite-population sign inference have
substantial prior literature. A stronger novelty claim would require a result
beyond these classical ingredients and stronger-classifier evidence; adding more
benchmark splits would not supply either.
