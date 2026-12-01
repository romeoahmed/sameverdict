# When Does Local Error Evidence Improve Selective Classification?

## Abstract

Can errors on nearby labeled examples tell a fixed classifier when to abstain?
For each query, we adjust its uncertainty by a fraction of the mean neighbor
residual (observed error minus reported uncertainty). We select the neighborhood
size and adjustment strength on held-out Validation data and measure Test
performance by the area under the risk–coverage curve (AURC).

Across ten overlapping splits, mean Test AURC on Covertype fell from 0.16767
to 0.14964 for logistic regression and from 0.12691 to 0.12137 for a multilayer
perceptron (MLP). Correction worsened the Digits/logistic and Moons/MLP rankings.
An extension reused the original 100 dataset/model/seed combinations and added 40. Shrinking the local residual by its estimated variance lowered mean AURC
relative to ordinary residual correction in eight of 14 settings and raised it
in six. On Spambase, blending uncertainty with local error gave lower AURC than
residual correction on all ten logistic regression splits. An oracle calculation
identifies when retaining within-neighborhood uncertainty reduces squared error.
The observed ranking gains vary across datasets and classifiers.

## 1. Question

A classifier may be confidently wrong in regions where its representation or
model family misses structure. Selective classification accepts some predictions
and abstains on the rest. At a given coverage (the fraction accepted), the aim
is to minimize the error rate among accepted predictions. We hold the classifier
fixed and ask whether errors observed among labeled neighbors help rank its
predictions on held-out examples.

## 2. Related work

Post-hoc selective prediction [1], joint classification/rejection learning [2],
and optimal reject strategies [3] establish the task and its conditional-error
target. KnowWhen holds the classifier fixed. Temperature scaling [4] addresses
probability calibration; post-hoc score comparisons [5] show why calibration and
selective ranking must be distinguished. Our probability and logit margins do
not reproduce [5]'s full normalization method or ImageNet experiments.

Trust Score [6] uses local class support. Our implementation estimates that
support from the same labeled Reference set used by the residual smoother.
Local recalibration (LoRe) [9] weights examples by feature similarity within
confidence bins. The ranking extension uses confidence alone to define
neighbors for one control. The subsequent fixed-batch repair study evaluates
a LoRe adaptation.

Population analyses of the area under the risk–coverage curve (AURC) [10]
and generalized risk evaluation [11] motivate explicit endpoint definitions.
The finite-prefix identities below specify our
estimator. The [citation audit](references.md) documents the scope of these
comparisons. We evaluate ranking under repeated splits from each dataset.

## 3. Problem formulation

Condition on the fitted classifier and representation throughout the population
arguments below. Let $(X,Y)$ follow a target distribution and let the classifier return
class probabilities $p(x)$ and a label, with a fixed class-tie rule:

$$
\hat y(x)=\arg\max_c p_c(x).
$$

For an uncertainty score $s$, define $g_\tau(x)=\mathbf{1}\{s(x)\le\tau\}$. Population
coverage and selective risk are

$$
C(\tau)=P(g_\tau(X)=1),\qquad
R(\tau)=P(\hat y(X)\ne Y\mid g_\tau(X)=1).
$$

Risk is undefined when coverage is zero. For a fixed classifier, define its conditional
error probability as $\eta_f(x)=P(\hat y(X)\ne Y\mid X=x)$. At a fixed coverage,
accepting the smallest $\eta_f$ values is optimal, allowing randomized acceptance at a
boundary tie. Intuitively, exchanging an accepted high-error point for a rejected
lower-error point cannot increase selected error [3].

The empirical risk-coverage curve orders $n$ test examples by increasing $s$. At prefix
size $j$, risk is the expected number of errors in the prefix divided by $j$. Our
discrete AURC is

$$
\operatorname{AURC}=\frac{1}{n}\sum_{j=1}^{n}R_j.
$$

Exact ties are averaged over uniform random permutations. If a tie block contains $b$
examples and $a$ errors, each position contributes expected error $a/b$. This removes
accidental dependence on file order. No risk value is invented at zero coverage, and
curves are not forced to be monotone. These expectations concern tie order
conditional on the observed Test set, not uncertainty about new labels.
For retrospective levels $\alpha\in\{0.8,0.9\}$, use
$j_\alpha=\max(1,\lfloor\alpha n\rfloor)$, with realized coverage $j_\alpha/n$.

### 3.1 Rank-dependent error penalties

Let $q_i$ be the expected error at rank $i$, with tied positions assigned their block
error fraction. Interchanging two finite sums gives

$$
\operatorname{AURC}
=\frac1n\sum_{i=1}^n q_i\sum_{j=i}^n\frac1j.
$$

Thus moving an error from rank $b$ to an earlier rank $a<b$, swapping with a correct
prediction in an untied ordering, increases AURC by

$$
\Delta\operatorname{AURC}=\frac1n\sum_{j=a}^{b-1}\frac1j.
$$

This finite-sample identity explains why early errors receive greater weight; it is
consistent with the broader weighted-risk viewpoint [10], not a new metric. For the
extension, define generalized risk at a prefix by $G_j=n^{-1}\sum_{i=1}^j q_i$ and
$G_0=0$. We adopt the area under the generalized risk–coverage curve (AUGRC) [11],
with linear interpolation between these empirical
prefixes, yielding

$$
\operatorname{AUGRC}
=\frac1{n^2}\sum_{i=1}^n (n-i+\tfrac12)q_i.
$$

The same swap costs $(b-a)/n^2$ in AUGRC. Both metrics penalize early errors, but their
weights differ. Neither certifies a fixed deployment threshold. The numerical identities
are independently checked against pairwise ranking and exhaustive tie-order calculations
in the tests.

## 4. Local error residual correction

Define reported uncertainty $u(x)=1-\max_c p_c(x)$. For a labeled reference set disjoint
from classifier training, compute

$$
e_i=\mathbf{1}[\hat y(x_i)\ne y_i],\qquad r_i=e_i-u(x_i).
$$

Fit a distance representation $z$ using training data only. Let $N_k(x)$ be the $k$
nearest reference examples in that representation. The proposed score is

$$
\boxed{s_\lambda(x)=u(x)+\lambda\bar r_k(x)},
\qquad
\bar r_k(x)=\frac{1}{k}\sum_{i\in N_k(x)}r_i,
\quad \lambda\in[0,1].
$$

Positive local residuals raise the score and negative residuals lower it.
Smaller $\lambda$ keeps the score closer to the classifier's uncertainty.
We retain values outside $[0,1]$ because clipping would tie distinct predictions.

### 4.1 Conditional-expectation interpretation

For the fixed classifier,

$$
E[r\mid X=x]=\eta_f(x)-u(x).
$$

Thus $u(x)+E[r\mid X=x]=\eta_f(x)$. Our neighbors use principal component
analysis (PCA) coordinates $Z=z(X)$, so the population smoothing target is
$E[r\mid Z=z(x)]$. Full correction using this population mean recovers
$\eta_f$ exactly when the mean
residual $\eta_f(X)-u(X)$ is measurable with respect to $Z$, up to null sets.
PCA selects coordinates by feature variance and offers no such guarantee.

Finite neighborhoods add sampling noise. Increasing $k$ can reduce variance
while averaging across distinct error regimes. The parameter $\lambda$ controls
the size of the resulting adjustment. The asymptotic conditions for
nonparametric consistency [14] do not follow from this fixed grid.

### 4.2 Order invariance and calibration

**Proposition 1.** Applying a strictly increasing function to $s$ preserves the
empirical risk-coverage curve and AURC, including the specified tie treatment.

**Proof.** A strictly increasing transformation preserves every strict order and every
equality. The ordered tie blocks and their error counts are unchanged. So are the
expected prefix risks. □

Therefore, improving the numerical interpretation of a score without changing its order
cannot improve AURC. Positive-temperature binary scaling preserves the
maximum-probability order in exact arithmetic. Multiclass scaling need not do so, and
numerical saturation can introduce ties. Calibration quality is not the primary endpoint
of this study.

### 4.3 Relation to local error and simple blending

Write local error as $\bar e_k$ and local uncertainty as $\bar u_k$. Then

$$
s_\lambda(x)
=(1-\lambda)u(x)+\lambda\bar e_k(x)
+\lambda\big(u(x)-\bar u_k(x)\big).
$$

The first two terms form the convex blend. At the same $k$ and $\lambda$, the
scores differ by exactly $\lambda(u(x)-\bar u_k(x))$. In the experiment,
Validation tunes each method separately on the same grid. Their Test comparison
therefore measures the performance of the two selection procedures.

**Proposition 2.** For a common fixed $k$ and $\lambda$, if two query points have the
same reference neighborhood, their residual-corrected score difference equals their
original uncertainty difference.

**Proof.** Their mean residual is the same constant, which cancels on subtraction:
$s_\lambda(x)-s_\lambda(x')=u(x)-u(x')$. In contrast, the convex blend multiplies this
difference by $1-\lambda$, because its local error term also cancels. □

Residual correction retains within-neighborhood variation in $u$, including
variation unrelated to error. If $u$ is constant throughout the neighborhood
and at the query, full correction equals the local error estimate.

### 4.4 A conditional approximation bound

For context, suppose a score satisfies $|s(x)-\eta_f(x)|\le\epsilon$ everywhere.
Represent selectors as acceptance probabilities $g(X)\in[0,1]$, with $C(g)=E[g(X)]$ and
$R(g)=E[\eta_f(X)g(X)]/C(g)$ when $C(g)>0$. Let $g_s$ and $g_\star$ select the smallest
$s$ and $\eta_f$ values at the same coverage $c>0$, randomizing at ties if needed.
Optimal ordering of $s$ gives $E[s g_s]\le E[s g_\star]$. Therefore

$$
E[\eta_f g_s]\le E[s g_s]+\epsilon c
\le E[s g_\star]+\epsilon c
\le E[\eta_f g_\star]+2\epsilon c.
$$

Dividing by $c$ yields $R(g_s)\le R(g_\star)+2\epsilon$. Applying this bound
to a fitted score would require an independently established uniform error
bound $\epsilon$.

## 5. Frozen experimental design

The [original protocol](protocol.md) defines localized label noise, its matched
uniform-noise control, noisy moons, Digits [7], and a fixed 20,000-row Covertype
subset [8]. Seeds 0–9 give stratified Train/Reference/Validation/Test partitions
of approximately 50/20/15/15%. Labels stratify the initial allocation; Test labels
then remain outside fitting and selection.

On Train we fit standardized logistic regression or a 64-unit multilayer
perceptron (MLP). We separately fit standardized, unwhitened PCA retaining
95% of feature variance for the neighbor searches. The MLP uses Adam,
500 epochs at most, and patience 30 on its internal Train holdout. Scaling uses
all Train; that internal holdout is not an external evaluation set. Pilot seeds
90–91 informed the MLP budget before the main study.

Reference supplies local errors/residuals, Trust class support, and temperature.
Validation AURC selects $k\in\{10,25,50\}$ and, where applicable,
$\lambda\in\{0,0.25,0.5,0.75,1\}$. Exact ties favor smaller strength, then
larger neighborhoods. Nested 25%, 50%, and full Reference budgets are selected
separately. Baselines include probability/entropy/margins, temperature, Trust,
local error, blending, and a constant-score random-order reference.

Validation also chooses thresholds at 80% and 90% coverage budgets, including
a whole tie block only when it fits the budget. Test reports actual coverage
and risk. Retrospective Test prefixes fix the accepted count directly.
Each pair of rankings uses the same fitted classifier. The standard deviation
across paired differences describes variation across overlapping splits.

## 6. Original results

Table 1 gives mean Test AURC across ten splits. Delta is residual minus maximum
probability. SD is the sample standard deviation of the paired differences.
A win requires an unrounded difference below $-10^{-12}$. Lower AURC is better.

| Dataset       | Classifier | Maximum probability | Residual |         Delta ± SD |  Wins |
| ------------- | ---------- | ------------------: | -------: | -----------------: | ----: |
| Local noise   | Logistic   |             0.17557 |  0.05503 | -0.12054 ± 0.01598 | 10/10 |
| Local noise   | MLP        |             0.09750 |  0.05482 | -0.04268 ± 0.01411 | 10/10 |
| Uniform noise | Logistic   |             0.16413 |  0.16084 | -0.00329 ± 0.00794 |  5/10 |
| Uniform noise | MLP        |             0.16061 |  0.16287 | +0.00227 ± 0.01417 |  5/10 |
| Moons         | Logistic   |             0.03859 |  0.02096 | -0.01763 ± 0.00154 | 10/10 |
| Moons         | MLP        |             0.01045 |  0.01177 | +0.00133 ± 0.00369 |  4/10 |
| Digits        | Logistic   |             0.00291 |  0.00566 | +0.00275 ± 0.00535 |  1/10 |
| Digits        | MLP        |             0.01104 |  0.00855 | -0.00249 ± 0.00568 |  7/10 |
| Covertype     | Logistic   |             0.16767 |  0.14964 | -0.01803 ± 0.00284 | 10/10 |
| Covertype     | MLP        |             0.12691 |  0.12137 | -0.00554 ± 0.00350 |  9/10 |

Localized noise supplies the intended favorable mechanism; uniform noise gives
small and inconsistent changes. Logistic/Moons benefits under linear-model
misspecification, whereas the stronger MLP already ranks those errors well.
Covertype's relative AURC reductions are about 10.8% and 4.4%; these are changes
in an integrated ranking metric, not ordinary classification-accuracy gains.

Table 2 compares local evidence with the same labeled Reference budget.

| Dataset / classifier     | Local error | Convex blend |   Trust | Residual |
| ------------------------ | ----------: | -----------: | ------: | -------: |
| Local noise / Logistic   |     0.05318 |      0.05503 | 0.06798 |  0.05503 |
| Local noise / MLP        |     0.05482 |      0.05530 | 0.06791 |  0.05482 |
| Uniform noise / Logistic |     0.16090 |      0.15888 | 0.16172 |  0.16084 |
| Uniform noise / MLP      |     0.16392 |      0.16175 | 0.16192 |  0.16287 |
| Moons / Logistic         |     0.02085 |      0.02101 | 0.02628 |  0.02096 |
| Moons / MLP              |     0.01267 |      0.00988 | 0.02027 |  0.01177 |
| Digits / Logistic        |     0.02565 |      0.00381 | 0.00314 |  0.00566 |
| Digits / MLP             |     0.03484 |      0.00740 | 0.00597 |  0.00855 |
| Covertype / Logistic     |     0.18057 |      0.15042 | 0.16797 |  0.14964 |
| Covertype / MLP          |     0.16363 |      0.11955 | 0.15006 |  0.12137 |

On Covertype, local error alone harms ranking while both combinations help.
Residual slightly beats blending for logistic regression; blending wins for the
MLP. Local error already explains much of the localized-noise improvement, and
Trust wins on Digits/MLP. The [complete report](results/ranking.md) retains all
probability scores and Reference-budget ablations.

![Mean risk-coverage curves](results/risk-coverage.png)

Figure 1. Mean risk at each nonempty ranked prefix across ten splits. All
selectors in a panel use the same predictions, so their curves meet at the
classifier's overall error rate at full coverage.

### Operating points and failures

For logistic/Covertype, retrospective 80%-coverage risk falls from 0.22646 to
0.21779. Validation-chosen thresholds instead yield Test coverages 0.79923 and
0.80270, with risks 0.22624 and 0.21845. Their roughly 0.779-percentage-point
risk difference is measured at slightly different coverages. Digits/MLP improves
AURC but worsens retrospective 80% risk from 0.00926 to 0.00972; Moons/MLP has
the reverse pattern. An aggregate ranking gain need not help a chosen budget.

Reference size also has mixed effects. Covertype/logistic residual AURC is
0.16518, 0.15915, and 0.14964 at 25%, 50%, and full Reference; Covertype/MLP
gives 0.12635, 0.12508, and 0.12137. Digits/logistic instead gives 0.00387,
0.00323, and 0.00566. More Reference data does not guarantee a better selected
ranking.

Digits/logistic exposes Validation selection error. Its seed-5 AURC rises from
about 0.00517 to 0.02229, and eight of ten splits choose nonzero correction despite
a zero-strength candidate. The harmonic rank penalties explain why a few early
errors can dominate this metric; the candidate menu alone offers no protection.

![Local-noise selection mechanism](results/mechanism.png)

Figure 2. Local-noise logistic regression, prespecified seed 0 and an 80%
Validation budget. In the first two panels, blue dots are accepted correct
predictions, red crosses are accepted errors, and gray dots are rejections.
The right panel shows the change in uncertainty for each Test point. Above the
dashed line the designed label-flip probability rises from 0.02 to 0.40.

## 7. Extension and analytical interpretation

The [extension protocol](extension-protocol.md) reuses the original models,
splits, and grids. It adds Spambase [12] and Banknote [13], deduplicated by feature
identity to 4,207 and 1,348 rows, and three selectors: positive-part variance
shrinkage, confidence-only neighbors, and jointly shuffled reference evidence.
Its 140 fits include the original 100 combinations; they are not independent
confirmation. [Full diagnostics](results/diagnostics.md) include AUGRC,
fixed thresholds, error counts, and paired comparisons.

On Covertype/logistic, residual AURC 0.14964 compares with 0.16857 for
confidence-only neighbors and 0.16784 after shuffling. Those implemented controls
do not reproduce the gain, but one shuffle supplies neither a permutation test
nor a causal explanation. Shrinkage improves eight of 14 setting means and worsens
six, including both Covertype models; it does not resolve Digits/logistic.

Spambase/logistic gives 0.02174 for maximum probability, 0.02466 for residual,
and 0.01940 for blending. Blending beats residual on every split. Banknote/MLP
is favorable to residual, falling from 0.00423 to 0.00225; Banknote/logistic has
very few errors and negligible room to improve. These outcomes retain blending
and residual as parallel comparators, with shrinkage exploratory.

For a fixed classifier and
representation, let $\eta=\eta_f(X)$, $Z=z(X)$,
$s_E=E[\eta\mid Z]$, and $s_R=u+E[\eta-u\mid Z]$. Expanding conditional
squares yields

$$
E[(s_R-\eta)^2]-E[(s_E-\eta)^2]
=E[\operatorname{Var}(u\mid Z)]
-2E[\operatorname{Cov}(\eta,u\mid Z)].
$$

Retaining within-representation uncertainty helps this oracle objective precisely
when twice the expected conditional covariance exceeds the expected conditional
uncertainty variance. This criterion concerns oracle squared error. Validation
AURC selects the fitted ranking, without access to Test labels.
[Derivation and numerical illustration](research-direction.md#4-oracle-approximation-and-finite-sample-shrinkage)

## 8. Limits and reproducibility

The synthetic locality mechanism was designed for the hypothesis. Natural-data
support is narrow; repeated splits overlap, pilots informed the design, and PCA
geometry can be unsuitable. No shift, group-fairness, or modern large-network
benchmark is included. Local selectors consume Reference labels unavailable to
raw maximum probability, while Trust, temperature, local error, and blending
expose useful same-resource comparisons.

Digits/logistic illustrates the cost of choosing a correction from sparse
Validation errors. A subsequent [repair study](results/repair.md) measures
the labels needed to certify an exchange on a fixed batch.

Retraining can change which examples are accepted and whether their predicted
classes are correct. A later comparison held purchases and accepted count
fixed. On MAGIC split 9200, both refits made 349 accepted errors. The proposed
exchange would have reduced the fixed classifier's count from 347 to 341,
but the audit retained the baseline after purchasing 64 labels. A follow-up
tested whether restricting the exchange to a size that could be audited in full
changed the number of accepted errors on further splits.
[Budget protocol](budget-protocol.md) · [Development results](results/budget.md) · [Exchange-size results](research-direction.md#12-can-the-audit-afford-the-proposed-exchange)

[Reproducibility](reproducibility.md) gives the commands and raw arrays needed
to replay the ranking results.

## References

1. Geifman, Y., and El-Yaniv, R. (2017). [Selective Classification for Deep Neural Networks](https://arxiv.org/abs/1705.08500). NeurIPS.
2. Geifman, Y., and El-Yaniv, R. (2019). [SelectiveNet: A Deep Neural Network with an Integrated Reject Option](https://proceedings.mlr.press/v97/geifman19a.html). ICML.
3. Franc, V., Prusa, D., and Voracek, V. (2023). [Optimal Strategies for Reject Option Classifiers](https://www.jmlr.org/papers/v24/21-0048.html). JMLR, 24(11), 1–49.
4. Guo, C., Pleiss, G., Sun, Y., and Weinberger, K. Q. (2017). [On Calibration of Modern Neural Networks](https://proceedings.mlr.press/v70/guo17a.html). ICML.
5. Cattelan, L. F., and Silva, D. (2024). [How to Fix a Broken Confidence Estimator: Evaluating Post-hoc Methods for Selective Classification with Deep Neural Networks](https://proceedings.mlr.press/v244/cattelan24a.html). UAI.
6. Jiang, H., Kim, B., Guan, M. Y., and Gupta, M. (2018). [To Trust Or Not To Trust A Classifier](https://research.google/pubs/to-trust-or-not-to-trust-a-classifier/). NeurIPS.
7. scikit-learn. [Digits dataset loader and provenance](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_digits.html). Accessed 2026-09-09.
8. scikit-learn. [Covertype dataset loader and provenance](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.fetch_covtype.html). Accessed 2026-09-09.
9. Luo, R., et al. (2022). [Local calibration: metrics and recalibration](https://proceedings.mlr.press/v180/luo22a.html). UAI, PMLR 180, 1286–1295.
10. Zhou, H., Van Landeghem, J., Popordanoska, T., and Blaschko, M. B. (2025). [A Novel Characterization of the Population Area Under the Risk Coverage Curve (AURC) and Rates of Finite Sample Estimators](https://proceedings.mlr.press/v267/zhou25y.html). ICML, PMLR 267, 79226–79253.
11. Traub, J., et al. (2024). [Overcoming Common Flaws in the Evaluation of Selective Classification Systems](https://proceedings.neurips.cc/paper_files/paper/2024/file/047c84ec50bd8ea29349b996fc64af4b-Paper-Conference.pdf). NeurIPS 2024.
12. Hopkins, M., Reeber, E., Forman, G., and Suermondt, J. (1999). [Spambase](https://archive.ics.uci.edu/dataset/94/spambase). UCI, DOI 10.24432/C53G6X.
13. Lohweg, V. (2012). [Banknote Authentication](https://archive.ics.uci.edu/dataset/267/banknote+authentication). UCI, DOI 10.24432/C55P57; repository donation 2013.
14. Stone, C. J. (1977). [Consistent Nonparametric Regression](https://websites.umich.edu/~jizhu/jizhu/wuke/Stone-AoS77.pdf). Annals of Statistics, 5(4), 595–620.
