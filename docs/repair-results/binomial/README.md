# Isolating finite-population information

This post-outcome comparison adds the conditional binomial tail to the exact
finite-population test and the earlier conditional KL bound. All fitted
proposals, labels, matched permutations, looks, and thresholds are unchanged.
The [proof](../../repair-theory.md#classical-comparators-and-repeated-looks)
establishes their pointwise ordering; this experiment measures its practical size.

## Fitted batches

At nominal 80% acceptance, mean annotation costs count both endpoints of each
queried pair, including audits that retain the baseline:

| Setting            | Exact paired | Binomial | Conditional KL | Exact savings over binomial |
| ------------------ | -----------: | -------: | -------------: | --------------------------: |
| Letter / logistic  |      130.816 |  146.848 |        186.112 |              16.032 (10.9%) |
| MAGIC / logistic   |      172.234 |  194.998 |        239.574 |              22.764 (11.7%) |
| HTRU2 / logistic   |      180.200 |  180.200 |        180.200 |                           0 |
| Letter / histogram |       42.000 |   42.000 |         42.000 |                           0 |

All three retain the same mean risk improvement in these examples. The tighter
comparator explains much of the earlier 28–30% advantage over the KL bound.
Finite-population information still saves labels, but the evidence supports a
smaller effect. Conservative conditional 95% Hoeffding intervals for savings
are [0.00, 37.64] on Letter and [7.55, 37.98] on MAGIC. Letter's interval does
not exclude zero. These intervals quantify only audit randomization on fixed
fitted batches, with no simultaneous or data-generalization coverage.

Complete [development](development-summary.json) and
[new-dataset](new-data-summary.json) summaries include every setting and method.
Their [development provenance](development-manifest.json) and
[new-dataset provenance](new-data-manifest.json) identify the audited input runs
and revised comparison script. Reference/Validation labels remain additional costs.

## Controlled populations

For `gain_dense` at 512 pairs, querying half the pairs gives adoption probabilities
0.8730 (exact), 0.7190 (binomial), and 0.4055 (KL). Mean stopping label counts are
423.296, 489.088, and 671.776. Exact therefore saves 13.5% relative to binomial
in this constructed population. `gain_sparse` gives the same 159.072 labels for
all three; `rare_gain` likewise gives 550.976. No universal saving is asserted.

![Five certificate comparisons](power.png)

[Power records and marginal Monte Carlo intervals](power.json) preserve all 18
fixed populations and 108,000 permutations. v3 adds the binomial column to v2;
the old four columns and sampled counts are checked for equality. The endpoint
at full sampling is an exact census, not a statistical early-certification result.
Previous [four-method evidence](../power/power.json) remains historical evidence.
