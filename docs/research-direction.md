# When Does Local Evidence Help Selective Classification?

This record preserves hypotheses, decisions, failures, and later refinements.
Sections 1–8 describe the locality/shrinkage extension as it was investigated;
Sections 9–11 record subsequent analysis and the separate fixed-batch study.
Statements about unimplemented comparators in the early sections describe that
stage, not the current repair proposal pool. The [paper](paper.md) consolidates
the historical ranking argument; the [repair results](repair-results/README.md)
cover the later target.

| Stage                        | Decision retained                                                                  |
| ---------------------------- | ---------------------------------------------------------------------------------- |
| Original ranking             | Residual helps structured errors but can damage strong rankings                    |
| Locality/shrinkage extension | Keep blending and residual; do not promote failed variance shrinkage               |
| Oracle analysis              | Separate squared-error resolution from finite-sample ranking                       |
| Finite-batch repair          | Freeze equal-size replacements; certify with explicitly purchased labels           |
| Closer comparator review     | Classical conditioning explains some gains; finite-population savings are narrower |

The extension's 140 combinations include the original 100. Its [protocol](extension-protocol.md),
[results](extension-results/README.md), and [diagnostics](extension-results/diagnostics.md)
retain all negative outcomes. Later fits and audit repetitions do not make reused
observations independent.

## 1. What needed reconsideration

The initial study established that feature-local residuals can reveal errors missed by
maximum probability. However, its strongest synthetic example was constructed to have
that structure, and its natural-data support was narrow. Digits/logistic also showed
that including a zero-correction validation candidate does not prevent harmful
selection. The results therefore motivated a study of when correction helps
and when it harms.

Three ambiguities remained. Was the information feature-local, or could a
one-dimensional confidence recalibrator recover it? Was local sampling variance the main
reason correction sometimes failed? Were apparent improvements robust to evaluating
accepted-error mass and realistic acceptance thresholds, rather than only an aggregate
ranking score? These questions are answerable without building a large architecture or
collecting many unrelated benchmarks.

The extension is informed by those earlier outcomes. Its original five datasets and
repeated seeds are reused for paired comparison, not counted as new independent
evidence. Spambase and Banknote were selected by task characteristics before their
outcomes were examined. They broaden the application coverage, but they are small
historical benchmarks, not a blinded external research replication.

## 2. Classical foundations and nearby work

Chow's reject-option analysis establishes the classical optimal error/rejection
tradeoff; the modern fixed-classifier formulation accepts the smallest conditional error
probabilities. This gives KnowWhen a well-defined target, rather than an arbitrary
confidence transformation. [[1]](#source-1) Nonparametric regression provides the older foundation
for estimating a conditional mean from neighboring observations. Stone's consistency
theory concerns asymptotic conditions; it does not certify our fixed $k$ grid or justify
an arbitrary PCA representation. [[2]](#source-2)

Shrinkage is also classical. James and Stein show how biased estimation can improve
quadratic risk in their multivariate normal setting. [[3]](#source-3) Our scalar local residual rule
has different assumptions. It should not be called a James–Stein estimator or inherit
that theorem's dominance guarantee. Its motivation is the elementary bias–variance
calculation in Section 4 below.

LoRe is the closest previously omitted calibration comparator. It uses feature
similarity within confidence bins and replaces confidence with weighted local
accuracy. [[4]](#source-4) KnowWhen instead retains the query's uncertainty and adds a local
error-minus-uncertainty mean. This is a real algebraic difference, but it does not
establish novelty. The extension's confidence-only control did not implement
LoRe. The later batch proposal pool adds a documented adaptation, without
claiming superiority to the published system.

Multicalibration asks for calibration across a specified rich collection of
subpopulations. [[5]](#source-5) It reinforces the distinction between global average confidence and
heterogeneous reliability. KnowWhen does not enumerate such a collection, prove subgroup
calibration, or evaluate protected-group fairness. Adding a local neighborhood does not
automatically provide any of those properties.

| Work                            | Relevant overlap                                      | Boundary for this project                                 |
| ------------------------------- | ----------------------------------------------------- | --------------------------------------------------------- |
| Chow; optimal reject strategies | Conditional error determines acceptance               | The optimal target is established theory                  |
| Nonparametric regression        | Local conditional-mean estimation                     | Fixed neighborhoods need empirical bias/variance scrutiny |
| LoRe                            | Feature-dependent local reliability correction        | Acknowledge directly; do not rename it as a new direction |
| Trust Score                     | Reference feature geometry for post-hoc confidence    | Keep the existing same-budget comparator                  |
| Multicalibration                | Reliability can vary across subpopulations            | No subgroup guarantee is implemented                      |
| Learn then Test                 | Calibrating policies with statistical risk guarantees | Separate future certification from score development      |

## 3. Implications of recent work

Zhou et al. (ICML 2025) characterize population AURC as a reweighted risk and study
finite-sample estimators. [[6]](#source-6) This makes the sensitivity of empirical AURC to early
errors a central methodological issue. For our exact discrete convention, the weight of
an error at rank $i$ is $n^{-1}\sum_{j=i}^n j^{-1}$. Reporting the same AURC estimate
faithfully is necessary, but insufficient to show utility at a specific acceptance
budget.

Traub et al. (NeurIPS 2024) propose AUGRC to assess the accepted errors that remain
undetected over coverage. [[7]](#source-7) We implement it as a secondary metric using linear
interpolation of expected cumulative accepted errors divided by sample size. Unlike
conditional error, this generalized risk is legitimately zero when nothing is accepted.
We retain AURC for parameter selection so that the extension does not quietly optimize
whichever metric happens to look favorable.

Rabanser and Papernot (NeurIPS 2025, arXiv v2) separate sources of selective
classification shortfall, including ranking and statistical components. [[8]](#source-8) Their work
already emphasizes that monotone recalibration cannot repair score ordering. KnowWhen's
monotonicity observation should therefore be presented as background reasoning, not a
novel proposition establishing priority.

Heng and Soh's _Know When to Abstain_ (first posted in 2025; ICLR 2026) uses a
Neyman–Pearson likelihood-ratio perspective, including covariate shift. [[9]](#source-9) It overlaps
both in task language and in the broad goal of post-hoc selection. The repository name
can remain a practical identifier, but the paper should use a descriptive title about
local evidence to avoid suggesting an association with that method. The extension
did not implement their methods or evaluate input shift. Section 10 records the
later Delta-KNN adaptation; shift robustness remains untested.

Recent work also includes zero-shot SC/OOD detector aggregation at UAI 2025 and
pairwise-query selective classification reported in May 2026. [[10]](#source-10), [[11]](#source-11) Those methods
use different information and evaluation settings. Rebuilding them here would expand the
task substantially: the former needs explicit OOD objectives, and the latter purchases
additional model queries. They are useful boundaries for scope, not interchangeable
baselines for the present fixed-score experiment.

Learn then Test provides one framework for explicit risk control. [[12]](#source-12)
A risk-control extension would require a calibration partition independent of score and hyperparameter fitting,
as well as an appropriate simultaneous selection procedure. The current empirical
validation thresholds are not that procedure. Conformal prediction-set coverage is also
not automatically conditional error control among accepted singleton predictions.

This literature search is a scoped overlap assessment, not proof that no identical
formula exists. Sources are original papers or official dataset records, inspected on
2026-09-09. Publication year and arXiv revision are distinguished; abstract-only
comparisons are used only for high-level scope, not to reproduce algorithms or endorse
unverified theoretical claims.

## 4. Oracle approximation and finite-sample shrinkage

Let $\eta(X)$ be the fixed classifier's conditional error probability, $u(X)$ its
reported uncertainty, and $Z$ the representation used for neighbors. Condition on the
fitted classifier and representation. Since uncertainty and conditional error are
bounded, the following second moments exist. Consider ideal population versions of full
local error and full residual correction:

$$
 s_E=E[\eta\mid Z],\qquad
 s_R=u+E[\eta-u\mid Z].
$$

Write $\eta_c=\eta-E[\eta\mid Z]$ and $u_c=u-E[u\mid Z]$. The local-error approximation
error is $-\eta_c$; the residual approximation error is $u_c-\eta_c$. Expanding the
squares yields the exact identity

$$
 E[(s_R-\eta)^2]-E[(s_E-\eta)^2]
 =E[\operatorname{Var}(u\mid Z)]
 -2E[\operatorname{Cov}(\eta,u\mid Z)].
$$

Consequently, $s_R$ has strictly smaller oracle mean squared error than $s_E$ if and
only if

$$
2E[\operatorname{Cov}(\eta,u\mid Z)]>E[\operatorname{Var}(u\mid Z)].
$$

Equality gives equal oracle error; reversing the inequality favors local error. If that
variation is mainly noise, local error can be preferable. If it contains information
lost by $Z$, residual correction can recover useful resolution. This gives a precise
interpretation to the earlier same-neighborhood score-difference observation. It does
not imply better AURC, describe finite-reference estimation error, or establish PCA as
the cause of an observed benchmark failure. It is an elementary decomposition, not a
claim of a previously unknown theorem.

A deterministic explanatory check uses independent balanced $Z\in\{-1,1\}$ and
$T\sim\operatorname{Uniform}[-1,1]$, with $\eta=0.25+0.08Z+aT$ and $u=0.25+0.12T$. The
squared-error advantage changes sign at $a=0.06$. Numerical midpoint quadrature verifies
the identity at 31 slopes using 20,000 balanced points. This check was added after
benchmark inspection to illustrate the algebra; it is not another learned-model
experiment or an external confirmation.

![Projection identity check](projection-results/projection.png)

The [script](../scripts/projection_check.py) and
[numeric evidence](projection-results/projection.json) make the illustration
reproducible. The setup deliberately isolates representation information and does
not estimate the unknown covariance on real test labels to select a method.

For finite-sample noise, suppose a local residual estimate $M$ is unbiased for a fixed
target $\mu$ and has variance $v$. A deterministic shrinkage coefficient
$\alpha\in[0,1]$ gives

$$
 E[(\alpha M-\mu)^2]=(1-\alpha)^2\mu^2+\alpha^2v,
 \qquad \alpha^*=\frac{\mu^2}{\mu^2+v},\qquad \mu^2+v>0.
$$

If $\mu=v=0$, the error is zero for every coefficient. Substituting $\max(0,M^2-v)$ for
signal energy motivates the positive-part factor $\max(0,1-v/M^2)$, with zero correction
when $M=0$. We estimate $v$ by local sample variance divided by $k$ and retain the
original validation-selected global $\lambda$. The factor adds no tuned parameter.
However, a random plug-in factor is not the oracle coefficient from the derivation;
local bias and variance estimation error are ignored. The experiment tests this
heuristic instead of assuming it works.

## 5. Dataset decisions

The added datasets have distinct roles rather than merely increasing the count. Spambase
tests numeric email-frequency features with moderate error counts; Banknote tests a
low-dimensional image-feature task with very few logistic errors. Official UCI archives
are pinned by SHA-256 and their numeric shape is verified. After first-occurrence
feature-only deduplication, they contain 4,207 and 1,348 rows respectively. Original row
counts are 4,601 and 1,372. [[13]](#source-13), [[14]](#source-14)

Deduplication prevents exact feature vectors from crossing splits. It also changes the
population weighting and retains the first source label if duplicate features have
conflicting labels. This choice uses feature identity and source order, not model
outcomes; it does not resolve label ambiguity or near-duplicate dependence. Spambase
also contains personalized vocabulary indicators, limiting modern-email external
validity. Random stratified splits cannot remove those source effects.

At this stage, the proposed next comparison prioritized mechanism discrimination
over increasing the number of tabular benchmarks. Large vision/language benchmarks would require
pretrained-model and representation decisions beyond this small project. A later
replication should prioritize one independently chosen moderate-error dataset with
provenance or group-aware partitions, and a faithful LoRe comparator, after freezing one
primary hypothesis. Section 10 records which parts of this extension-stage
proposal were later evaluated under the different finite-batch target.

## 6. Extension outcomes

Each number below is mean Test AURC across ten paired, overlapping splits. All selectors
share the same trained classifier. Lower is better; differences are not changes in
ordinary classification accuracy. The table includes all 14 settings.

| Dataset / model          | Maximum probability | Residual | Shrinkage | Convex blend | Confidence-only | Shuffled |
| ------------------------ | ------------------: | -------: | --------: | -----------: | --------------: | -------: |
| Banknote / logistic      |            0.000108 | 0.000105 |  0.000103 |     0.000110 |        0.000108 | 0.000108 |
| Banknote / MLP           |            0.004233 | 0.002253 |  0.002514 |     0.002566 |        0.005042 | 0.004038 |
| Covertype / logistic     |            0.167675 | 0.149643 |  0.152338 |     0.150419 |        0.168567 | 0.167842 |
| Covertype / MLP          |            0.126912 | 0.121369 |  0.122467 |     0.119547 |        0.127131 | 0.127025 |
| Digits / logistic        |            0.002907 | 0.005661 |  0.005281 |     0.003813 |        0.002831 | 0.003216 |
| Digits / MLP             |            0.011037 | 0.008546 |  0.008064 |     0.007398 |        0.010679 | 0.010910 |
| Local noise / logistic   |            0.175567 | 0.055027 |  0.054691 |     0.055031 |        0.173382 | 0.169381 |
| Local noise / MLP        |            0.097497 | 0.054820 |  0.053855 |     0.055300 |        0.097434 | 0.095359 |
| Moons / logistic         |            0.038590 | 0.020960 |  0.020772 |     0.021013 |        0.038616 | 0.038102 |
| Moons / MLP              |            0.010447 | 0.011773 |  0.011622 |     0.009881 |        0.010977 | 0.010447 |
| Spambase / logistic      |            0.021741 | 0.024656 |  0.024420 |     0.019397 |        0.021983 | 0.023513 |
| Spambase / MLP           |            0.018839 | 0.020305 |  0.020393 |     0.018705 |        0.020235 | 0.019039 |
| Uniform noise / logistic |            0.164129 | 0.160842 |  0.161287 |     0.158883 |        0.152444 | 0.165179 |
| Uniform noise / MLP      |            0.160609 | 0.162875 |  0.165389 |     0.161754 |        0.150328 | 0.163732 |

The implemented controls support a role for spatial association in several settings. On
Covertype/logistic, residual AURC 0.149643 compares with 0.168567 for confidence-only
neighbors and 0.167842 after shuffling. The same qualitative contrast appears on local
noise, Moons/logistic, and Banknote/MLP. One fixed shuffle is a negative control; it
does not supply a permutation p-value or prove a causal mechanism.

Shrinkage improves mean AURC over residual correction in eight of 14 settings, but
worsens six, including both Covertype models. It only partly reduces the large
Digits/logistic failure. The local variance estimate is therefore insufficient as a
general reliability gate. Selecting it as the new default would not satisfy the
predeclared goal of preserving the existing advantages.

Spambase is the most useful new negative case. Residual correction harms mean AURC for
both models, while convex blending improves it. For logistic regression, blending beats
residual correction on all ten splits. The comparison shows that the way local evidence
is combined with pointwise uncertainty matters even when geometry, labels, and search
budgets are shared.

Banknote/MLP is a new favorable case: residual correction lowers mean AURC from
0.004233 to 0.002253. Banknote/logistic, however, has only 0–4 Reference errors,
0–5 Validation errors, and 0–3 Test errors across splits. Its tiny absolute
improvements cannot substantiate a broad effectiveness claim. Error counts are
more informative here than a large-looking percentage reduction.

The uniform-noise confidence-only control improves the observed ranking. That control is
not constrained to be monotone, so this does not contradict invariance under monotone
recalibration. It also does not mean spatially uniform label noise makes a fitted
classifier's conditional error constant: classifier mistakes can still vary. The result
cautions against equating every gain with geometric locality.

## 7. Alternative metrics and deployed thresholds

The additional metrics preserve the central Covertype finding: logistic AUGRC
falls from 0.10092 to 0.09345 with residual correction, and MLP AUGRC falls from
0.07992 to 0.07787. This supports more than an isolated early-prefix advantage,
although it still does not certify a particular deployment policy.

Other comparisons change. On Local-noise/MLP, shrinkage improves AURC from 0.05482 to
0.05385 but slightly worsens AUGRC from 0.04030 to 0.04038. On Moons/logistic, AURC
improves from 0.02096 to 0.02077 while AUGRC worsens from 0.01720 to 0.01730. This is
why the report keeps both metrics without redefining the primary endpoint.

Banknote/MLP illustrates an operating-point reversal. Residual has better AURC than
blending, yet their mean Test risks at Validation's 80% budget are 0.00241 and 0.00125,
with coverages 0.79655 and 0.79163. These are different accepted sets and slightly
different actual coverages, not a matched-coverage dominance test. The full diagnostics
report every defined-risk count and selected zero strengths.

## 8. Research decision and remaining comparisons

The study retains residual correction and convex blending as parallel comparators and
organizes its conclusions by favorable and unfavorable regimes. The optional extension
adds only three selectors, two cached data sources, and secondary reporting; no new
dependency or classifier family was introduced. The oracle resolution criterion provides
an explanation to investigate, rather than a reason to rename the heuristic or promote
it to the default.

The present evidence does not justify a universal safe-improvement claim or academic
novelty claim. It supports a narrower empirical conclusion: feature-local
evidence can add information beyond confidence, but preserving within-neighborhood
confidence and trusting finite residual estimates both have costs. Those costs remain
visible across new data and secondary endpoints.

The extension-stage next step proposed for publication-level development was a frozen comparison
with faithful LoRe and one independent dataset, together with a validation-only decision
rule whose label budget is counted. Formal certification would be a separate subsequent
step with its own held-out data. Those extensions are deliberately not presented as
completed or necessary for the current result.

## 9. Subsequent analytical clarification

Subsequent numerical refactoring preserved the observed results. The paper derives the
harmonic cost of moving an error forward and the corresponding AUGRC cost. These exact
finite-sample identities explain why different endpoints can disagree; they do not
rescue the failed shrinkage hypothesis or supply a new performance theorem.

The representation identity is about mean squared approximation to conditional error.
The swap identities are about ranking. Keeping those objectives separate prevents the
bias–variance calculation from being misused as an AURC guarantee. The [citation
audit](references.md) records direct sources and access limitations; the [verification
record](reproducibility.md#verification-record) records reproduction of the rewritten
pipeline.

## 10. Subsequent finite-population repair study

The next stage implemented a separate partially labeled deployment-batch target,
recorded in [the repair protocol](repair-protocol.md). It keeps exact acceptance
count, freezes the replacement before querying labels, and uses a conditional
hypergeometric test of net error reduction. Its mathematical review covers
conditional validity, a union bound over looks, the variance role of pairing,
and a coupling bound for rare gains. These use classical ingredients; they do
not establish a new area of research.

The 42-fit pilot was followed by the unchanged 210-fit main development study,
then 90 fits on three newly introduced datasets. A controlled study separates
joint discordance from marginal error totals. Review then added a closer
conditional Chernoff comparator using exactly the same saved observations. It
explained away the original sparse-case advantage; an additional cost advantage
remained in mixed-sign controlled populations and some logistic-model datasets.
The full chronology and negative cases remain in
[the result assessment](repair-results/README.md).

Two hoped-for claims failed: estimated-score matching did not materially reduce
annotation cost, and strong MLP/histogram models on the new datasets generally
had little repairable risk. LoRe and Delta-KNN score adaptations are now present
in this separate proposal pool; statements above about their absence describe
the historical extension. The current implementation is not a reproduction of
their complete published experiments.

The retained direction is finite-batch certification with explicit label costs,
not a universally improved residual score. The experiment is useful and the
guarantee is precise; publication-level novelty and broadly significant benefits
for strong predictors remain unestablished. Large neural or LLM experiments are
therefore deferred rather than added as a substitute for a mathematical advance.

## 11. Whole-project review: exact computation and a stronger comparator

The next review separated fitting, pure policy calculations, evidence I/O, replay,
and rendering. This made a removable computation in the certificate visible:
the supremum over feasible population discordance totals is attained at the
largest feasible even total. The proof uses symmetry and a one-crossing ratio
of hypergeometric masses; an odd census is the boundary case. The
[full derivation](repair-theory.md#one-tail-evaluation-of-the-supremum) and independent
combinatorial test preserve the original test's meaning while replacing the
nuisance-total scan with one tail evaluation. Candidate ordering is also reused
across replacement caps. Neither change retunes an experiment.

Taking the even-population limit gives the conditional binomial tail as a valid
closer comparator. P-values are nondecreasing from the exact finite-population tail to
the binomial tail and then the conditional KL bound. At identical thresholds and
looks, the exact method therefore stops no later than binomial, which stops no
later than KL. The stronger comparator was added after seeing v2,
with the same observations and looks; it is an explicitly post-outcome analysis.

For 512-pair `gain_dense`, mean label costs are 423.296 (exact), 489.088
(binomial), and 671.776 (KL). `gain_sparse` gives 159.072 for all three. On the
new Letter/logistic and MAGIC/logistic batches at 80% acceptance, savings over
binomial are 10.9% and 11.7%, smaller than the earlier 28–30% KL comparison.
The conservative conditional Monte Carlo interval includes zero for Letter and
excludes it for MAGIC. Complete [five-method evidence](repair-results/binomial/README.md)
retains all other settings and the no-gain cases.

The clarified contribution is a compact, auditable implementation with a precise
finite-batch guarantee and demonstrated savings in some regimes. Conditioning,
local error modeling, active comparison, and finite-population tails are all
established ideas. The endpoint proof improves computation and interpretation;
it does not by itself establish publication-level novelty. The earlier failures
of shrinkage, estimated-score matching, and strong-model repair remain part of
the research assessment alongside the refined comparator results.

## Sources

Numbered links in the text point to the entries below. Sources are grouped by
topic; the [citation audit](references.md) explains which claims they support
and records the limits of the comparisons.

### Foundations and local reliability

- <a id="source-1"></a>**[1] [On Optimum Recognition Error and Reject Tradeoff](https://doi.org/10.1109/TIT.1970.1054406)**

  C. K. Chow (1970). IEEE Transactions on Information Theory 16(1), 41–46. Original text
  consulted via an [archived
  copy](https://www.researchgate.net/profile/Fabrice-Clerot/post/Do-you-know-a-Bayes-classifier-which-creates-unrecognized-regions/attachment/59d61e9ec49f478072e97562/AS%3A271742742794240%401441799926252/download/Chow%2B-%2BOn%2Boptimum%2Brecognition%2Band%2Breject%2Btradeoff.pdf);
  publisher access was restricted.

- <a id="source-2"></a>**[2] [Consistent Nonparametric Regression](https://websites.umich.edu/~jizhu/jizhu/wuke/Stone-AoS77.pdf)**

  Charles J. Stone (1977). Annals of Statistics 5(4), 595–620. Original paper,
  university-hosted copy.

- <a id="source-3"></a>**[3] [Estimation with Quadratic Loss](https://www.math.tau.ac.il/~yekutiel/eBayes/james_stein_1961.pdf)**

  W. James and C. Stein (1961). Proceedings of the Fourth Berkeley Symposium, 361–379.
  University-hosted source link retained from the exploration stage; direct PDF
  retrieval was unsuccessful during the later review. The bibliographic record
  and scope checks are documented in the [citation audit](references.md).

- <a id="source-4"></a>**[4] [Local Calibration: Metrics and Recalibration](https://proceedings.mlr.press/v180/luo22a.html)**

  Rachel Luo et al. (2022). UAI, PMLR 180, 1286–1295. Full paper consulted for the
  confidence-bin and local-accuracy construction.

- <a id="source-5"></a>**[5] [Multicalibration: Calibration for the (Computationally-Identifiable) Masses](https://proceedings.mlr.press/v80/hebert-johnson18a.html)**

  Ursula Hebert-Johnson, Michael Kim, Omer Reingold, and Guy Rothblum (2018). ICML, PMLR
  80, 1939–1948.

### Selective classification, evaluation, and risk control

- <a id="source-6"></a>**[6] [A Novel Characterization of the Population Area Under the Risk Coverage Curve (AURC) and Rates of Finite Sample Estimators](https://proceedings.mlr.press/v267/zhou25y.html)**

  Han Zhou, Jordy Van Landeghem, Teodora Popordanoska, and Matthew B. Blaschko (2025).
  ICML, PMLR 267, 79226–79253.

- <a id="source-7"></a>**[7] [Overcoming Common Flaws in the Evaluation of Selective Classification Systems](https://proceedings.neurips.cc/paper_files/paper/2024/file/047c84ec50bd8ea29349b996fc64af4b-Paper-Conference.pdf)**

  Jeremias Traub et al. (2024). NeurIPS.

- <a id="source-8"></a>**[8] [What Does It Take to Build a Performant Selective Classifier?](https://arxiv.org/html/2510.20242v2)**

  Stephan Rabanser and Nicolas Papernot (2025). NeurIPS 2025 as identified in the
  authors' arXiv record; version 2, 24 October 2025.

- <a id="source-9"></a>**[9] [Know When to Abstain: Optimal Selective Classification with Likelihood Ratios](https://arxiv.org/abs/2505.15008v3)**

  Alvin Heng and Harold Soh. First posted 2025; version 3, 3 March 2026;
  [ICLR 2026 proceedings](https://proceedings.iclr.cc/paper_files/paper/2026/file/3fe2a777282299ecb4f9e7ebb531f0ab-Paper-Conference.pdf).
  The extension-stage comparison used the abstract. Full-paper formula checking
  followed when the repair study added Delta-KNN.

- <a id="source-10"></a>**[10] [Optimal Zero-shot Regret Minimization for Selective Classification with Out-of-Distribution Detection](https://proceedings.mlr.press/v286/dadalto-camara-gomes25a.html)**

  Eduardo Dadalto Câmara Gomes and Marco Romanelli (2025). UAI, PMLR 286, 1497–1520.
  Scope comparison based on the proceedings abstract.

- <a id="source-11"></a>**[11] [Improving Selective Classification with Pairwise Queries for Binary Classification](https://arxiv.org/abs/2605.30615)**

  Harsh Vardhan, Sunav Choudhary, Natwar Modani, and Arya Mazumdar (2026). arXiv, 28 May 2026. Scope comparison based on the authors' abstract; the record links a related
  journal DOI.

- <a id="source-12"></a>**[12] [Learn then Test: Calibrating Predictive Algorithms to Achieve Risk Control](https://arxiv.org/abs/2110.01052)**

  Anastasios N. Angelopoulos, Stephen Bates, Emmanuel J. Candès, Michael I. Jordan, and
  Lihua Lei (2021).

### Dataset records

- <a id="source-13"></a>**[13] [Spambase](https://archive.ics.uci.edu/dataset/94/spambase)**

  Mark Hopkins, Erik Reeber, George Forman, and Jaap Suermondt (1999). UCI Machine
  Learning Repository, DOI 10.24432/C53G6X, CC BY 4.0.

- <a id="source-14"></a>**[14] [Banknote Authentication](https://archive.ics.uci.edu/dataset/267/banknote+authentication)**

  Volker Lohweg (2012; donated 2013). UCI Machine Learning Repository, DOI
  10.24432/C55P57, CC BY 4.0.
