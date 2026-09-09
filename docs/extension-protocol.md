# Locality and noise extension protocol

This exploratory extension was specified on 2026-09-09 before running the new selectors
or examining outcomes on the two additional datasets. It responds to already observed v1
failures and is not an independent confirmation of v1. The [original
protocol](protocol.md) and [original results](results/README.md) remain the reference
study. The extension reuses their 100 dataset/model/seed combinations and adds 40
combinations; repeated fits are not additional independent observations.

## Question and hypotheses

Does useful feature-local error evidence survive comparison with confidence-only
information, and can a variance-based correction reduce failures when that evidence is
weak? A successful refinement should improve on residual correction without losing the
structured-noise and Covertype advantages. It must also be compared with the simpler
convex blend. Failure to beat blending is a negative result, even if maximum probability
is beaten.

## Frozen scope

- Seven datasets: the original five, plus Spambase and Banknote Authentication.
- Two unchanged classifiers, unchanged Train-only PCA geometry, split seeds 0–9.
- Original 50/20/15/15 stratified split and all existing baselines and budgets.
- Three additional selectors, each using the existing 15-candidate k/lambda grid.
- No new dependency, classifier search, representation hyperparameter search,
  or test-label tuning. The confidence-only control is a prespecified alternate
  representation.
- Parameters minimize Validation AURC; tie preference remains weaker correction,
  then more neighbors. Secondary metrics never choose parameters.

Spambase has 4,601 original rows and 57 features; Banknote has 1,372 rows and four
wavelet-derived features. Their roles are respectively a distinct moderate-error binary
application and a low-dimensional sparse-error stress test. Both are small numeric
public UCI datasets under CC BY 4.0. They are newly evaluated in this project, not newly
collected data or proofs of broad external validity.

Archive URLs, expected SHA-256 hashes, member names, and original shapes are pinned in
data.py. Reject nonfinite values and unexpected binary labels. Before splitting, retain
only the first source row of each exact feature vector, ignoring labels when deciding
which row to keep; preserve source order. This prevents exact feature duplicates
crossing partitions, but changes the evaluation population and does not remove near
duplicates or source-level dependence. Do not interpret these small historical datasets
as modern deployment benchmarks.

## Selectors

Let $m$ be the mean reference residual in a $k$-neighborhood, and let $v$ be its sample
variance divided by $k$. The shrinkage score is

$$
s=u+\lambda m\max(0,1-v/m^2),\qquad m\ne0.
$$

The correction is zero when $m=0$. This has no additional tuned hyperparameter. It is a
positive-part plug-in rule, not a certified confidence interval. Spatial bias, sparse
errors, and uncertainty in estimated variance remain failure modes.

The confidence-only control uses nearest neighbors in one-dimensional uncertainty
instead of PCA features, then the original residual formula. It is not LoRe: LoRe also
uses feature similarity and confidence bins and resets confidence to local accuracy. The
shuffled control jointly permutes reference errors and uncertainties relative to
reference positions with fixed RNG seed 731, preserving the marginal error/confidence
relationship. It destroys feature-local evidence. One permutation is a mechanism
control, not a permutation significance test.

## Evaluation and decisions

Primary: paired Test AURC, SD of paired differences, wins/ties/losses against both
maximum probability and original correction; compare mean convex-blend outcomes. Wins,
ties, and losses use the original report tolerance of $10^{-12}$; Validation candidate
comparisons retain exact tie breaking.

Secondary: empirical AUGRC, integrated with linear interpolation of expected
accepted-error mass (zero at zero coverage); unchanged fixed Validation thresholds at
80% and 90%; actual Test coverage and conditional risk. Zero accepted predictions still
have undefined conditional risk. Equal scores use uniform random tie order.

Inspect all 14 dataset/model combinations, including zero-error cases. Report reference
and validation error counts and selected correction strengths to expose sparse-label
regimes. Do not compute independent-split significance tests. Source changes after
outcome inspection require an explicit adaptation note. Software-only fixes may be
followed by full reproduction; reproduction is not a fresh statistical sample. Keep raw
evidence and compact report artifacts separate.

## Sources

- Luo et al. (UAI 2022), [Local calibration: metrics and recalibration](https://proceedings.mlr.press/v180/luo22a.html).
- Zhou et al. (ICML 2025), [A Novel Characterization of the Population Area Under the Risk Coverage Curve (AURC) and Rates of Finite Sample Estimators](https://proceedings.mlr.press/v267/zhou25y.html).
- Traub et al. (NeurIPS 2024), [Overcoming Common Flaws in the Evaluation of Selective Classification Systems](https://arxiv.org/abs/2407.01032).
- UCI, [Spambase](https://archive.ics.uci.edu/dataset/94/spambase).
- UCI, [Banknote Authentication](https://archive.ics.uci.edu/dataset/267/banknote+authentication).
