# Coverage-preserving batch repair: development protocol

Fitted protocol: `paired-repair-v1`. Specified on 2026-09-09 before inspecting
new empirical repair outcomes. Later comparator amendments are dated research
development, with the original fitted choices preserved. This is an internal
research protocol, without external registration. The seven existing datasets
supply development evidence; the later three-dataset evaluation is identified
separately below.

## Question and boundary

Can a frozen selective classifier's acceptance set be improved, at exactly the
same batch acceptance count, with a finite-sample certificate using labels only
on the proposed replacement? How much certification efficiency comes from
discarding shared decisions, pairing, and finite-population information?

The target is a fixed, initially unlabeled deployment batch. Base predictions,
scores, acceptance sets, pair matching, and audit sample orders are frozen before
any deployment labels are revealed. Queried labels are used to approve or reject
the entire proposed replacement, not to alter individual predictions or to fit
new scores. Evaluation reveals all remaining labels only after the decision.
The guarantee is conditional on this fixed batch and its fixed labels, over
audit sampling. It is not a guarantee for future independent inputs or a claim
of population risk control. Audited examples remain part of the batch target;
their annotations are charged and do not replace the classifier's predictions.

This is a deliberate new setting alongside the historical four-way experiment.
The historical Test-label invariant remains unchanged. Here the deployment pool
is explicitly partially labeled by the audit; it must never be called an
untouched Test set. A batch guarantee needs no distribution-shift assumption,
but says nothing about unexamined batches.

## Mathematical construction

Let both acceptance sets have size $q>0$. Their difference consists of $r$
outgoing and $r$ incoming items. Match the two sets using label-independent
information and write $Z_j=e_{o_j}-e_{i_j}\in\{-1,0,1\}$. The batch risk reduction is

$$
R_0-R_1=\frac{1}{q}\sum_{j=1}^r Z_j.
$$

The reduction is an elementary identity, not an academic novelty claim. Draw
$m$ pairs uniformly without replacement. Let $a,b$ be the observed positive and
negative counts, $h=a+b$. The total population nonzero count $t$ satisfies
$h\le t\le r-m+h$. Conditional on $h$, $a$ is hypergeometric with population
size $t$ and positive population count $K$. Under the null of nonpositive total
gain, $K\le\lfloor t/2\rfloor$. Therefore

$$
p=\max_{h\le t\le r-m+h}
P\{\operatorname{Hypergeom}(t,\lfloor t/2\rfloor,h)\ge a\}
$$

is a valid p-value; use $p=1$ when $a\le b$. The proof conditions on $h$,
uses stochastic monotonicity in $K$, and observes that the true $t$ is included
in the supremum. At a census, every strict improvement has $p=0$ and every
null has $p=1$. Paired sign testing and hypergeometric inversion are classical;
the research question concerns this construction's utility and limits, not
priority for its ingredients.

Separate candidates and repeated looks require a predeclared allocation of the
error budget. A single fixed-look p-value is not anytime-valid. The algorithm
must not refit or choose pairing after inspecting deployment labels. Whole-pair
sampling without replacement is necessary; arbitrary active pair choice is not
covered by this proof.

For independent Bernoulli labels with fixed error probabilities, sorting both
sides by true error probability minimizes expected discordance
$\sum_j(p_{o_j}+p_{i_j}-2p_{o_j}p_{i_j})$ by the rearrangement inequality.
This is an oracle variance-design observation, not a test-power theorem. Sorting
by estimated scores is a heuristic and must be compared with random matching.

## Initial verification before fitted experiments

- Exhaustive null rejection probabilities for small finite populations.
- Exact census behavior, including zero errors and equal risks.
- Independent hypergeometric interval coverage calculations.
- Matching does not change acceptance masks or attainable gain.
- Label-independent tie breaking and exact acceptance budgets.
- Explicit accounting for audit labels and every repeated look.

## Fitted development study, frozen before the pilot

Use the existing seven datasets and 50/20/15/15 split, renaming the last partition
Deployment batch to make its acquired-label role explicit. Pilot seeds are 90
and 91; main seeds are 100--109. The pilot may motivate revisions, which must be
recorded before further experiments. The old data remain development data even
with new splits. Classifiers are the unchanged logistic and 64-unit MLP plus
histogram gradient boosting (200 iterations, no early stopping). Classifier and
geometry fitting remain confined to Train. Reference supplies
temperature fitting, local evidence, and the direct error predictor described
below. All neighborhood scores share the Train-fitted standardized PCA geometry.

At each coverage 0.8 and 0.9, Validation first chooses the smallest accepted error
count among maximum probability, entropy, probability margin, logit margin, and
temperature scaling. Ties follow that order. Validation then chooses a challenger
from these five scores and the following Reference-trained candidates:

- Residual and blend: the existing 15-candidate grid each.
- Local error: the existing three neighborhood sizes.
- LoRe: 15 equal-width confidence bins and the paper's dimension-normalized
  Laplacian kernel, $\gamma\in\{0.1,0.4,1.6\}$. Empty bins retain original
  uncertainty. This reproduces the score formula with explicitly different
  geometry/bandwidth selection, not the authors' entire experiment.
- Delta-KNN: mean log-distance to correct minus error reference populations,
  $k\in\{50,25,10\}$, plus weights $\{0,0.1,1,10\}$ times maximum-probability uncertainty.
  Each reference population caps its own k. With either population absent,
  mark the method unavailable and retain original uncertainty.
- A direct error predictor: histogram boosting on [PCA coordinates, uncertainty],
  100 iterations, seven leaves, L2 regularization 1, no early stopping. Reference
  is its training set. A one-class Reference gives the constant observed rate.

For each challenger, examine replacement caps {0.025, 0.05, 0.1, 1.0} times the
Validation size. Minimize accepted error count, then replacement count, then
enumeration order. Keeping the baseline is the first candidate. Once selected,
only the winning baseline/challenger scores are computed for Deployment; the
same cap fraction applies to its batch size. For partition size $n$ and coverage
$c$, the accepted count is $\max(1,\lfloor cn\rfloor)$. Ties use a saved label-independent random permutation.

Match the outgoing and incoming sets by ascending challenger score. A random
matching control permutes the incoming set before independent uniform pair
sampling. Audit 100 independently drawn sampling/matching repetitions per
fixed fitted trial. These repetitions measure conditional audit behavior; they
are not independent classifier/data replications.

Inspect pair counts $\{8,16,32,64,128,256,512\}$, capping at the available $r$
and removing duplicate looks. If $r>512$, the schedule ends before a census;
failure to certify by that point retains the baseline. Every certificate variant
receives total alpha $0.05$, divided across both coverages and the possible looks
for that coverage.
The first passing look adopts the entire proposed replacement. Otherwise retain
the baseline. The separate-total comparator uses two one-sided hypergeometric
endpoints (alpha/2 each). The range comparator uses the Hoeffding--Serfling bound
for differences in $[-1,1]$, with correction $1-(m-1)/r$. All three methods use the
exact census outcome when $m=r$. Each matching/certificate combination is a
separate algorithm; the family guarantee does not permit choosing between them
after their audit labels are examined.

Primary outcomes: actual batch risk change at exactly equal coverage, false
adoption rate on non-improving proposals, adoption probability on improving
proposals, audit label count (two unique labels per sampled pair), and the
fraction of all audits that certify before a replacement census. Report the
proposal's unguarded gain, baseline full-batch error, and Reference/Validation
label costs. Do not count a replacement census as a statistical power gain.

Paired differences between overlapping fitted splits are descriptive. Repeated
audit randomizations allow conditional binomial Monte Carlo intervals but cannot
establish generalization to other datasets. Independent evaluation data and the
controlled finite-population power study will be frozen separately before their
outcomes are examined. Development changes and negative findings remain in the
research record; exploratory results do not become confirmation by renaming them.

## Closest additional literature

- [Active Comparison of Prediction Models, NIPS 2012](https://papers.nips.cc/paper_files/paper/2012/hash/92fb0c6d1758261f10d052e6e2c1123c-Abstract.html):
  label-efficient comparison of a baseline and challenger is established work.
- [Active, anytime-valid risk controlling prediction sets, NeurIPS 2024](https://arxiv.org/abs/2406.10490):
  active labeling and sequential validity are established; our finite-population
  conditional sign construction is not a reproduction of that algorithm.
- [Policy Learning with Abstention, AISTATS 2026](https://proceedings.mlr.press/v300/sawarni26a.html):
  abstention and safe baseline improvement also occur in causal policy learning.
- [Prediction-Powered Active Testing, July 2026 preprint](https://arxiv.org/abs/2607.08347):
  loss residualization with proxy predictions is already used for active testing.
  Its asymptotic inference differs from the finite-population target here.

This search narrows the research question but does not establish novelty.

## Pilot observation and subsequent freeze

The 42-trial pilot (seeds 90 and 91) was audited before starting the main study.
It showed early label savings on some Covertype and moons proposals, harmful
unguarded proposals on several datasets, and many small improvements requiring
a complete replacement census. Score matching did not consistently improve on
random matching. No proposal grid, matching rule, classifier, or audit schedule
was changed after these observations. Main seeds 100--109 retain v1 exactly.

The following controlled study was fixed after the pilot and before its own
outcomes. It isolates certification from proposal learning; it is not independent
evidence that learned proposals generalize. Population sizes are 32, 128, and 512
pairs. In units of population/32, joint outgoing/incoming error counts
(00, 01, 10, 11) are:

| Case        | Counts         | Purpose                                        |
| ----------- | -------------- | ---------------------------------------------- |
| null_sparse | (15, 1, 1, 15) | Equal risks, little discordance                |
| null_dense  | (8, 8, 8, 8)   | Equal risks, more discordance                  |
| harmful     | (10, 8, 6, 8)  | Negative total gain                            |
| gain_sparse | (14, 0, 4, 14) | Positive gain, low discordance                 |
| gain_dense  | (8, 6, 10, 8)  | Same marginal risks and gain, more discordance |
| rare_gain   | (15, 0, 1, 16) | One unit of gain, mostly concordant pairs      |

Use seed 20260909, 10,000 uniform permutations for null/harmful cases and 2,000
for positive cases. Inspect pair fractions 1/16, 1/8, 1/4, 1/2, 3/4, and 1,
rounding upward and deduplicating. Allocate alpha 0.05 equally across these
looks for each separate algorithm. Save sample joint counts, decisions, exact
Clopper--Pearson Monte Carlo intervals, and source provenance. Report rejection
probability at each cumulative budget and separate the census endpoint. Intervals
describe Monte Carlo uncertainty for each fixed population, not dataset variation.

## New-dataset evaluation freeze

Before inspecting any fitted outcomes on these datasets, fix MAGIC, HTRU2, and
Letter Recognition as the new-dataset evaluation. Use all deduplicated rows,
the same 50/20/15/15 stratified splits, seeds 200--209, all three classifiers,
and the unchanged v1 proposals, matching, caps, coverages, and audit rules.
These datasets were not used for earlier selector or repair development.
Repeated splits still overlap and must not be described as independent trials.
This is prospective within-project evaluation, not an external replication.

Source archives, members, exact shapes, and SHA-256 checksums are pinned in
`data.py`. Feature-only deduplication keeps the first source occurrence before
splitting. MAGIC labels g/h map to 0/1; Letter A--Z map to 0--25; HTRU2 retains
its 0/1 labels. No class balancing, task-specific tuning, or subsampling is added.

- [MAGIC, UCI 159](https://archive.ics.uci.edu/dataset/159/magic+gamma+telescope):
  R. Bock; simulated telescope events, 19,020 rows and 10 features. The source
  warns that its class frequencies and asymmetric scientific costs make simple
  accuracy unsuitable for the original physics task. Here equal-cost binary
  error is only a benchmark of the generic repair method, not a scientific
  event-selection recommendation.
- [HTRU2, UCI 372](https://archive.ics.uci.edu/dataset/372/htru2): Robert Lyon;
  17,898 pulsar candidates, eight numeric features, a minority positive class.
  Overall selective risk is the predeclared target; subgroup or positive-class
  safety is not certified.
- [Letter Recognition, UCI 59](https://archive.ics.uci.edu/dataset/59/letter+recognition):
  David Slate; 20,000 letter feature vectors, 16 features, 26 classes. Our split
  differs explicitly from the source's conventional first-16,000 training split.

All three UCI records specify CC BY 4.0. Archive downloads and schema inspection
preceded this freeze; no classifier outcome on these datasets was inspected.

The first new-data run stopped after MAGIC because NumPy rejected HTRU2's
embedded carriage-return line endings. The loader was corrected to decode with
universal newlines, without changing values, labels, or the experimental design.
The incomplete run is retained locally; the full study was rerun in a fresh path.

## Closer-comparator amendment

After inspecting `paired-power-v1`, review identified that its comparators did
not isolate the classical benefit of conditioning on discordance. The controlled
study v2 therefore adds the conditional Bernoulli-KL Chernoff bound derived in
[the theory note](repair-theory.md), with identical counts, seed, permutations,
looks, and alpha allocation. It receives the same exact census rule. All v1
methods and their evidence remain unchanged. This addition is a post-outcome
comparison, explicitly not a new preregistered discovery. The fitted v1 protocol
remains unchanged; its saved permutations also allow a separate supplemental
comparison without refitting any proposal.

## Exact-tail comparator and computational reduction

The subsequent whole-project review derived the
[one-tail identity](repair-theory.md#one-tail-evaluation-of-the-supremum).
It evaluates the same v1 supremum without enumerating nuisance totals. Candidate
selection also reuses each proposal ordering across caps. Both are numerical
refactors; they change neither fitted v1 choices nor its statistical design.

The identity exposes a closer comparator: the conditional binomial upper tail,
which keeps exact tail evaluation while dropping finite-population information.
Controlled `paired-power-v3` adds it to all previous methods on the identical
108,000 permutations. Supplemental `paired-conditional-supplement-v2` adds it to
the same saved matched audits on all 300 fitted trials. Each comparator retains
the same looks, alpha allocation, and exact census rule.

This is a post-outcome refinement of the comparison, not a new preregistration.
No model, proposal, pairing, sampling seed, or coverage is retuned. The
[additional evidence](repair-results/binomial/README.md) preserves the older
four-method records and separates finite-population gains from looseness in the
KL tail bound. Its results include the settings with no additional gain.
