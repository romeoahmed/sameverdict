# Certifying fixed-batch replacements with fewer labels

On the fixed MAGIC/logistic batches at 80% acceptance, the paired audit
reduced mean risk from 0.14947 to 0.13161 and used 22.76 fewer labels on
average than the conditional binomial test. On HTRU2/logistic, both tests used
the full replacement census. A certificate concerns the proposed exchange on
the sampled batch, at the same accepted count as the baseline.

The [protocol](../repair-protocol.md) dates the fitted design and subsequent
comparator amendments. The [theory](../repair-theory.md) gives the sampling
assumptions, false-adoption bound, and label-budget limit for rare gains.

## Evidence and main outcomes

The original three certificates were evaluated on 210 development fits and
90 fits on MAGIC, HTRU2 and Letter. The conditional Kullback–Leibler (KL)
bound and binomial test were added after those outcomes and reuse the same
proposals and sampled pairs.
[Original three-certificate tables](repair-tables.md) ·
[Reproduce all five methods and intervals](../reproducibility.md#fixed-batch-repair-210-development-and-90-new-dataset-fits)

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
a census of the replacement pairs. These data leave little room for risk reduction at those operating points.

## What the controlled experiment isolates

In the 512-pair `gain_sparse` and `gain_dense` populations, both marginal error
totals and total improvement are identical. Only their joint coupling changes.
By half the pair budget, the exact test adopts with probabilities 1.000 and
0.873, respectively. Expected total query counts are 159.1 and 423.3 labels.
This demonstrates the role of discordance in this controlled design.

The conditional KL bound also averaged 159.1 labels in the
sparse case. Conditioning on discordance sufficed to recover the saving over
separate intervals there. In the dense case the KL bound averaged 671.8 labels
and had half-budget adoption probability 0.4055, compared with 0.873 for the exact
test. This comparison combined two effects. The later conditional binomial
comparator also evaluates an exact tail, but treats the discordant draws as
independent. It averaged 489.1 labels and reached 0.7190 half-budget power.
Against this comparator the finite-population test saved 13.5% in the dense
case, with no additional saving in the sparse or rare-gain cases. The
controlled run includes 95% binomial Monte Carlo intervals.

For the 512-pair dense null, the paired test adopted by the final look in
1.26% of simulated audits. The error budget for this controlled comparison was
5% across the scheduled looks.

![Controlled power for five certificates](power.png)

## Failure cases and limits

- The matched exact test falsely adopted once in 22,500 development null audits
  and once in 9,100 new-dataset null audits. The denominators include empty
  replacements and repeated audits of the same fitted batch. Each early false
  adoption counts even when a census would have rejected the proposal.
- Score matching and random matching differed in mean label cost by less than
  0.4% in each study. The oracle argument for matching known error probabilities
  did not translate into substantial savings with estimated scores.
- Small or absent gains often required a replacement census. Under uniform
  sampling, even a test designed for a one-error gain may need most pairs to
  encounter the one that changes the outcome. [Budget bound](../repair-theory.md#a-budget-limitation-for-rare-improvements)
- The LoRe and Delta-KNN comparisons apply to the adaptations evaluated here,
  which share the same PCA geometry and Reference budgets.
