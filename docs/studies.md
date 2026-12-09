# Equal-coverage results on frozen batches

Two experiments asked when a label budget supports a safe switch at unchanged
coverage. One controls the distribution of gains in each stratum. The other
holds out entire wilderness areas. The registered protocols were frozen at
`cc17463`, the geographic plans and ranks at `0977640`, and the results at
`0036f80`. The exploratory analysis compares additional methods on these same
revealed outcomes. [Frozen protocol](protocol.md)

## Frozen controlled study

Six populations each have 24 shared prediction changes and 24 exchanges. A
census costs 72 labels. The following counts are approvals on 128 matched
permutation ranks. At 16 labels these five methods share a uniform pooled
order. At 36 and 55 they take all shared units first, then the same exchange
order. A method can stop before the end of that stream.
[All 342 cells, including costs, gains and null errors](results/controlled.csv)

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

At 36 labels only six exchanges fit after the singleton census. The old
doubling schedule has no look. At 55 labels it misses the fifteenth affordable
exchange. Adding that look raised moderate-signal approvals from 44 to 98.
Using the entire level there raised them to 117, with mean gain 10.97 at
cost 54. Stratified directional auditing approved 60, with mean gain 5.62 at
cost 51.28. Under strong improvement both always approved, with directional
auditing spending 30.72 labels against 54 at terminal.

Holding the directional test fixed gives a different comparison. For strong
improvement at budget 16, shared-first, proportional, variance and information
allocation approved 0, 38, 35 and 0 times. At budget 55 they approved the
shared-led sparse change 25, 53, 25 and 34 times, and the exchange-led sparse
change 84, 81, 91 and 94 times. Both sparse changes correct nine errors.
Thus the stratum carrying the improvement matters even at fixed total gain.

On the two opposing populations at budget 16, exact null error for the pooled
endpoint was $1859443/39856141$ and $3971/165722$, respectively. The frozen
symmetric, directional and fixed-stratum designs had zero error
on both. Full censuses always gave the true decision. At budget 55 on the
moderate population the proportional directional whole switch gave 5.62
mean corrections, the fixed and label-selected completed prefixes each
gave seven, and the simultaneous family certified none. On the shared-positive
opposing population the best completed prefix gained one at full budget
despite the whole-policy tie. Prefix results describe their registered order.
Across the 128 ranks the maximum marginal Monte Carlo standard error for
an approval rate is 0.045.

## Frozen geographic holdout

The screen verified the archive SHA-256, loaded its 54 predictor columns and
deduplicated by predictors alone. All 581,012 vectors were unique. It used
the four wilderness indicators to form disjoint splits, then removed them.
LR, HG and MLP and the LR/MLP scalers used only the 16,000 training plots
from areas 1 and 3. MLP early stopping used its internal training split.
The LOCAL selector fitted its scaler and 32-neighbor regression on the
remaining 2,000 reference plots using LR correctness as the response.

Each of the four target batches from areas 2 and 4 had 768 plots. Target
features determined predictions and the top 614 scores per policy, with ties
broken by original row ID. No target label entered fitting, eligibility or
pairing. The protocol and executable were frozen at `cc17463`. At `0977640`
the digest of all ordered accepted maps, all 20 candidate screens and 60
uniform random ranks were sealed. Only after that checkpoint did the evaluator
decode outcomes for the union of accepted IDs. The audit process received
labels only on charged requests. Of 80 candidate–budget cells, 48 met the mixed,
over-budget criterion. Among those, 24 had an unaffordable singleton census.
Another 16 cells allowed a full mixed census and 16 belonged to one-stratum
selector comparisons. Every screened cell was evaluated.
[Label-blind screen](results/covertype-screen.csv) · [Sealed ranks](results/covertype-ranks.json)

Each entry gives the number of accepted errors avoided by switching. Parentheses
show the contributions from shared predictions and exchanges. LR is logistic
regression, HG is histogram gradient boosting, MLP is a multilayer perceptron,
and LOCAL changes only the LR acceptance rule. Each reverse switch has exactly
the opposite gain.

| Target batch | LR to HG | MLP to HG | LR to LOCAL |
| --- | ---: | ---: | ---: |
| Neota 1 | −54 (−17, −37) | −57 (−14, −43) | +2 (0, +2) |
| Neota 2 | −40 (−19, −21) | −44 (−13, −31) | +5 (0, +5) |
| Cache la Poudre 1 | −19 (−7, −12) | +76 (+61, +15) | −1 (0, −1) |
| Cache la Poudre 2 | −13 (−12, −1) | +60 (+43, +17) | −1 (0, −1) |

In Cache la Poudre the shared prediction changes accounted for most of the
benefit of replacing the MLP. A certificate confined to acceptance exchanges
would target only 15 and 17 of the 76 and 60 errors avoided there.
LR to HG increased errors in all four batches. The source-fitted local
selector changed risk only through exchanges and had smaller effects of
both signs. These are observed differences on the four batches. The data
supply two held-out geographic environments. [Blackard (1998), Covertype, UCI Machine Learning Repository](https://archive.ics.uci.edu/dataset/31/covertype)

### Decisions under a binding label budget

In each of two areas there are two batches. Each batch has two cross-model
comparisons (LR/HG and MLP/HG), each run in both directions. Exactly one
direction of each comparison improves on that batch. The 72 improving
opportunities per method are **four batches × two beneficial directions per
batch × three eligible budgets × three ranks**. The reverse directions supply
72 harmful opportunities. The same three ranks recur across budgets and
methods for each candidate. Each improving opportunity receives equal weight.
The two regime columns each have denominator 36. Mean labels include all
144 trials. Net and missed corrections count the same plots again at each
budget and rank.

| Method | Approved | $s>B$ | $s\le B$ | Harmful switches / 72 | Mean labels | Net corrections | Missed corrections |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Scheduled with final look | 46 | 18 | 28 | 0 | 137.47 | 2,534 | 733 |
| Terminal only | 50 | 18 | 32 | 0 | 148.88 | 2,648 | 619 |
| Fixed-stratum terminal | 31 | 3 | 28 | 0 | 149.33 | 1,598 | 1,669 |
| Symmetric, variance allocation | 25 | 4 | 21 | 0 | 132.60 | 1,433 | 1,834 |
| Directional, variance allocation | 25 | 0 | 25 | 0 | 134.73 | 1,356 | 1,911 |
| Directional, information allocation | 24 | 0 | 24 | 0 | 135.68 | 1,291 | 1,976 |

With $s>B$, the scheduled and terminal columns use exactly the same two-price
pooled endpoint. Across both regimes, every improving trial approved by
directional–variance also passed the terminal test on its registered design.
Another 25 passed only at terminal. Its higher realized yield cost 14.15
more labels per trial on average. The two anytime tests with variance
allocation tied on approval count but exchanged four successes in each
direction. Those successes had different gain sizes. At the same directional
test, information allocation gained one approval and lost two against
variance on matched trials. The mathematical power gain in the 16-pair
example did not yield a general improvement in these deployments.

Conditional on being a positive primary trial, terminal approval counts at
budgets 64, 128 and 256 were 11, 18 and 21 out of 24, respectively.
Directional–variance had 0, 7 and 18. At budget 512 every mixed policy
difference could be censused (296–414 labels). Every method made the exact
decision and spent 347.25 labels on average. The four selectors had census
costs 92–100. None were approved at 64 labels. At 128, 256 and 512 all six
designs censused them, adopting the two beneficial selectors and declining the
two harmful ones. Unconditional retention realized zero corrections.
Unconditional switching realized the signed gain on each row at zero audit
cost. Pairing each cross-model update with its reverse forces their aggregate
unconditional gain to zero by design.

**Within-batch variation.** For HG to LR on Neota 1 at budget 128, the
information allocator's three decisions were approve, retain and approve,
using 110, 128 and 72 labels. The batch gain stayed at +54. Of 24 beneficial
candidate–budget cells, the three ranks disagreed in six cells for the
terminal test and in three for directional–variance. The paired counts
summarize audit randomization. The geographic sign reversals above describe
variation across batches. Three ranks per candidate give descriptive counts
of audit outcomes. All four batches share one set of source-fitted models.
The error guarantee follows from the [sampling and test proofs](theory.md).

## Exploratory post-outcome analysis

We reused the revealed outcomes, frozen maps and identical ranks. We crossed
four stratified tests with two acquisition rules (uniform pooled order and
predictable variance allocation). On the uniform order we also tested the
one-dimensional sign process and the two-price terminal test. Before either
test stops, two methods assigned the same stream receive precisely the same
ordered purchases. The one-dimensional tests require uniform pooled purchases.
The comparison covers all 24 controlled population–budget cells and all 48
primary geographic cells. The [280 aggregate cells](results/exploratory.csv)
include the nulls, costs and corrections. They summarize 32,160 rank decisions.
The one-look pooled comparator uses pooled sampling
in both regimes here. At $s\le B$ the frozen terminal comparator used a
singleton census first. Its results are tabulated separately above.

**Covertype.** Each entry counts approvals on 36 beneficial decisions. Costs
in the last column average over those same 36, with no conditioning on approval.
The 36 harmful decisions in each regime yielded zero approvals for every design.

| Test | Allocation | $s>B$ | $s\le B$ | Mean labels, $s>B$ |
| --- | --- | ---: | ---: | ---: |
| Two-price terminal | Pooled | 18 | 32 | 84.56 |
| One-dimensional sign | Pooled | 14 | 30 | 70.81 |
| Stratified sign | Pooled | 0 | 21 | 84.56 |
| Stratified sign | Variance | 0 | 25 | 85.33 |
| Symmetric | Pooled | 3 | 20 | 81.97 |
| Symmetric | Variance | 4 | 21 | 81.81 |
| Rate-aware, guarded signs | Pooled | 5 | 20 | 79.67 |
| Rate-aware, guarded signs | Variance | 4 | 22 | 80.50 |
| Equal capital mixture | Pooled | 4 | 21 | 80.89 |
| Equal capital mixture | Variance | 4 | 23 | 80.97 |

Across all **72 improving opportunities**, the one-dimensional anytime test
(`pooled-sign`) approved **44** (14 + 30), compared with **50** for a single
pooled endpoint (18 + 32). On the **same pooled draws**, the four stratified
anytime tests approved **21, 23, 25 and 25** (sign, symmetric, rate, mixture).
With variance allocation they approved 25, 25, 26 and 27. For conditional
signs on these draws the larger observed power loss came from fitting two
predictors and allowing opposing stratum gains under the null (44 to 21).
Keeping the pooled design and changing from a single endpoint to anytime
sign evidence cost six approvals. Each contrast changes a test as a whole:
the separate contributions of the null optimization and predictive likelihood
remain unidentified.

At $s>B$, the frozen 0 versus 18 comparison also changed acquisition. Holding
the pooled draws fixed isolates the switch from stratified to pooled sign
evidence: 0 to 14. All 14 also passed the pooled endpoint. Four more passed
only there. On those 36 beneficial trials, early stopping
saved 495 labels (13.75 per decision) and missed 196 more corrections than
the endpoint. Including the 36 harmful trials reduced mean savings to 6.88.
Changing only the stratified sign allocator from pooled to variance gave
0 to 0 at $s>B$ and 21 to 25 at $s\le B$. Changing the predictor on a
fixed allocator also rescued some approvals. Rate-aware jointly changes
discordance-rate prediction and the sign tail, so the table does not
attribute every change to one of those two components. Both `pooled-sign`
and the rate-aware test, including its 3/4 one-sided prior weight, were
constructed after seeing these outcomes. The [prospective ACS and sensor study](prospective.md) evaluates the same
contrast on new, independently sealed batches.

**What the zeros changed on the same path.** In Cache la Poudre batch 1,
MLP to HG, budget 128, the first frozen variance rank ended with counts
$(+,-,0)=(34,10,26)$ on 178 singletons and $(10,3,16)$ on 118 exchanges.
The maximizing neutral null has $(T,K)=(44,34)$ and $(102,39)$, for layer
gains $+24,-24$. All 16 exchange zeros would have had to appear in those
29 purchases, an event of probability
$\binom{102}{13}/\binom{118}{29}=2.91\times10^{-12}$. This probability
never enters the neutral conditional-sign likelihood. The full likelihood
instead fits $(111,64)$ and $(61,22)$ with gains $+17,-17$.
Applying the four combinations of zero and sign bets to the *same endpoints*
separates their contributions. Capital 20 is the approval threshold.

| Frozen variance rank | Neutral zeros, one-sided signs | Neutral zeros, guarded signs | Rate bet, one-sided signs | Rate bet, guarded signs |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2.284 | 1.756 | 470.436 | 361.703 |
| 2 | 0.183 | 0.145 | 708.739 | 561.269 |
| 3 | 0.0068 | 0.0075 | 0.0553 | 0.0614 |

On the first two ranks, using the zero frequency accounts for the crossing.
The sign guard alone reduced evidence. On the third, all four missed. These
are likelihood diagnostics at a common endpoint. The approval and cost
comparisons use each test’s actual first crossing. To reproduce the other
two endpoint calculations from the likelihood formulas, the singleton and
exchange histograms are $(34,6,28),(7,4,19)$ on rank 2 and
$(30,7,27),(7,10,15)$ on rank 3. [Likelihoods and null searches](theory.md)

**Controlled populations.** At 16 labels on the strong improvement, the
same pooled permutations yielded 10/128 stratified sign approvals, 100/128
one-dimensional sign approvals and 122/128 endpoint approvals. Mean costs
were 15.34, 11.64 and 15.34. Changing only the stratified sign allocator to
variance gave 35/128. On moderate improvement the corresponding pooled
counts were 1, 8 and 20. Early purchase savings depend on signal strength.

At 55 labels on sparse shared-led improvement, variance allocation gave
25 stratified sign, 72 symmetric, 90 rate-aware and 77 mixture approvals. On the
equally beneficial exchange-led population the same methods gave 91, 30,
74 and 71. The guarded predictor recovered information from zeros in the
first case and lost approvals in the second. The mixture gives a worst-case
capital bound. Its approval count can fall below those of both components.

On the opposing nulls at budget 16, ignoring stratum membership lets both
pooled tests approve some harmful-or-neutral changes. Summing exactly over
the next available stratum at each completed purchase, the pooled sign
error was 18691213/1195684230 (1.56%) for positive shared units and
133/12126 (1.10%) for positive exchanges, versus 4.67% and 2.40% for the
terminal test and zero for the stratified sign test. The 128 registered
pooled sign draws produced two and three false approvals respectively.
These are neutral updates. The stratified test retains useful information
about the opposing strata on these nulls. The exact pooled rates can be
reproduced with `opposing_error(16, "pooled-sign", "pooled", sign)` from
`experiments.controlled`, using `sign=1` and `sign=-1`.

## Reproduction

Use fresh directories. The field screen requires the optional experiments
group. Its regenerated accepted maps must match the digest recorded before
the target outcomes were decoded. The audits and exploratory replay use the
standard library. The original checkout at `0036f80` retains the raw frozen
decision table. The current runner writes all original decisions and purchases
locally and a [144-row aggregate](results/covertype-summary.csv) covering
both gain directions, unconditional controls, one-stratum and census cases.

```sh
uv sync --locked
uv run --locked python -m experiments.controlled runs/controlled
cmp runs/controlled/cells.csv docs/results/controlled.csv
mkdir -p data
curl -fL https://archive.ics.uci.edu/ml/machine-learning-databases/covtype/covtype.data.gz -o data/covtype.data.gz
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
uv run --locked --group experiments python -m experiments.covertype screen \
  --ranks docs/results/covertype-ranks.json --out runs/screen
cmp runs/screen/screen.csv docs/results/covertype-screen.csv
uv run --locked python -m experiments.covertype evaluate \
  --plan runs/screen --ranks docs/results/covertype-ranks.json --out runs/field
cmp runs/field/summary.csv docs/results/covertype-summary.csv
uv run --locked python -m experiments.explore \
  --plan runs/screen --ranks docs/results/covertype-ranks.json --out runs/exploratory
cmp runs/exploratory/cells.csv docs/results/exploratory.csv
```

At the original reproduction checkpoint, a source refit reproduced the pre-reveal screen,
maps and ranks. All 43,776 frozen controlled outcomes, 1,600 geographic
decisions and 1,440 geographic purchase transcripts matched their original
files byte for byte. A separate leakage check made the outcome field
unparseable on every row outside the 18,000 train/reference IDs. Refitting
from those masked rows and the source labels reproduced the sealed map digest
(`4b91011c4a82164a985e87ef5df2293db40bf3dae6013aa7167c6d6aa7daa31e`).
The train, reference and target partitions also had zero pairwise overlap
even when comparing only the 50 model predictors.
