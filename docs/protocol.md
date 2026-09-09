# Experimental protocol

Protocol identifier: `local-residual-v1`. Written before the main batch on 2026-09-09.
This is a frozen course-project protocol, not a registered study.

## Question and estimand

For a fixed classifier, does adding a local estimate of observed error minus reported
uncertainty improve the ranking of future errors? The primary endpoint is the paired
change in discrete AURC relative to maximum probability. Negative differences favor
correction. Comparisons against local error, convex blending, Trust Score, entropy,
probability margin, logit margin, and temperature scaling contextualize the
paired comparison.

Write $u=1-\max_c p_c$, $r=e-u$, and $\bar r_k$ for the mean Reference residual
in a $k$-neighborhood. The score is $s=u+\lambda\bar r_k$, without clipping. We test
local structure, a matched uniform-noise control, a misspecified decision boundary, a
small real multiclass task, and a larger real tabular task. We expect weaker benefits
when the classifier already ranks its errors well or reference errors are scarce.
Neither the hypothesis nor Validation selection guarantees improvement on Test.

## Datasets

All synthetic data use NumPy's explicit `default_rng(2026)` or the corresponding
scikit-learn generator with `random_state=2026`. Dataset generation is independent of
partition seeds. Each loaded feature/label pair is SHA-256 fingerprinted.

| Name            | Samples | Definition                                                                                                                  |
| --------------- | ------: | --------------------------------------------------------------------------------------------------------------------------- |
| `local_noise`   |   6,000 | Features uniform on $[-2,2]^2$; clean label is $x_1>0$; flip probability 0.40 for $x_2>0.5$ and 0.02 elsewhere              |
| `uniform_noise` |   6,000 | Same features and clean boundary; constant flip probability 0.1625, matching the local model's population-average flip rate |
| `moons`         |   6,000 | `make_moons(noise=0.25, random_state=2026)`                                                                                 |
| `digits`        |   1,797 | scikit-learn's bundled 8-by-8 optical digit dataset, ten classes                                                            |
| `covertype`     |  20,000 | Fixed stratified subset of UCI Covertype, selected with seed 2026; labels remapped from 1–7 to 0–6                          |

The first two tasks match expected label noise, not necessarily realized noise counts or
fitted classifier errors. The local-noise construction is deliberately favorable to
locality and is a mechanism demonstration, not evidence of broad real-world superiority.
Covertype retains its published features; standardizing binary indicators as well as
continuous variables is a simple fixed convention.

## Partitions and models

Each seed generates stratified Train/Reference/Validation/Test partitions of
approximately 50/20/15/15 percent. Rounding is recorded in each trial. Three successive
`train_test_split` calls use seed, seed+1, seed+2. Labels are used for stratification.
Once partitions are assigned, Test labels do not enter training, geometry, temperature,
neighbor selection, strength, or threshold.

- Logistic regression: standard scaler, default L2 regularization and solver,
  `max_iter=1000`, explicit random state.
- MLP: standard scaler, one 64-unit ReLU hidden layer, default Adam optimizer,
  `max_iter=500`, `early_stopping=True`, `n_iter_no_change=30`, explicit random state.
  Its internal 10% early-stopping holdout is drawn only from Train. Scaling uses
  all of Train; the internal early-stopping set is not a separate evaluation set.
- Neighborhood geometry: a separate training-only standard scaler followed by
  unwhitened full-SVD PCA retaining 95% of variance. The same geometry is used by
  all neighborhood methods. PCA is never fitted on Reference or Test.

Both classifiers share external partitions. All selectors share one frozen classifier
per trial. Warnings and training iterations are recorded. Native linear algebra uses one
thread; no GPU is required.

## Selectors and selection

Every score is oriented so smaller means more confident. Write $p_{(1)}$ and
$p_{(2)}$ for the largest and second-largest class probabilities.

| Selector            | Score or fitting convention                                                                                       |
| ------------------- | ----------------------------------------------------------------------------------------------------------------- |
| Maximum probability | $1-\max_c p_c$                                                                                                    |
| Entropy             | $-\sum_c p_c\log p_c$, with $0\log0=0$                                                                            |
| Probability margin  | second-largest p minus largest p                                                                                  |
| Logit margin        | $\log p_{(2)}-\log p_{(1)}$; probabilities floored at the smallest normal float                                   |
| Temperature         | Minimize Reference NLL over $\log T\in[-3,3]$; use scaled maximum probability                                     |
| Trust               | Negative other-class / predicted-class nearest distance after per-class density filtering; density k=10, trim=0.1 |
| Local error         | Mean Reference error among $k$ nearest neighbors                                                                  |
| Blend               | $(1-\lambda)u+\lambda\bar e_k$                                                                                    |
| Residual            | $u+\lambda\bar r_k$                                                                                               |
| Random reference    | Constant score; curve is the expectation under random tie ordering                                                |

Trust uses the same labeled Reference budget as local error and residual methods, rather
than giving it the larger classifier-training set. Its density radius uses the kth other
neighbor, reduced when a class is small; boundary ties are retained. This is a
documented implementation of the paper's idea, not a bitwise reproduction of the
authors' release. Distances equal to zero use a machine-epsilon denominator.

Neighbor-distance ties follow the library's ordering for the recorded Reference order;
they are not averaged across all possible tied neighbors. This is distinct from
uncertainty-score ties, whose ranking metrics are averaged analytically.

Choose $k\in\{10,25,50\}$, strength $\lambda\in\{0,0.25,0.5,0.75,1\}$. Minimize
Validation AURC independently for each selector. Exact ties prefer smaller strength,
then larger $k$. Local error tunes only $k$. Residual and blend have equal search
budgets. The strength-zero candidate permits validation to recover the baseline but is
not a test-time safety guarantee. Save every candidate's Validation AURC.

Repeat residual and local-error selection with the first 50% and 25% of the shuffled
Reference indices. These nested subsets isolate reference-budget effects while holding
classifier, geometry, validation, and test data fixed. They are not necessarily
class-stratified. Smaller subsets are not promised to perform worse on every split. No
geometry or hyperparameter grid is selected using main results.

## Metrics and operating policies

AURC is the arithmetic mean of expected prefix error rates at coverages
$1/n,2/n,\ldots,1$. Within an exact score tie, average uniform permutations.
Do not invent zero-coverage risk or use file order to break ties. Numerical
near-ties remain distinct.

Secondary ranking endpoints are risk at $\lfloor0.8n\rfloor$ and $\lfloor0.9n\rfloor$
accepted examples, and the fraction of errors captured by rejecting the remainder after
$\lfloor0.8n\rfloor$ acceptance. For very small $n$, at least one example is used. No
observed errors means the capture ratio is undefined and represented by JSON null.

Separately, use Validation scores to choose deterministic thresholds with budgets
0.8 and 0.9. Accept complete score-tie blocks with `score <= threshold`; reject a
boundary block if accepting it would exceed the Validation budget. Freeze the
threshold and report actual Test coverage, accepted count, and conditional risk.
Coverage can shift on Test. Zero acceptance has undefined risk. The constant-score
random reference has no useful deterministic partial-coverage policy; its all-reject
threshold is not presented as a deployable random selector.

## Batches and interpretation

Pilot seeds 90 and 91 were examined before the main batch. The initial MLP used patience
10 and max_iter 300; pilot inspection exposed early underfitting, motivating patience 30
and max_iter 500. Logit margin and equal-budget convex blending were added as stronger
baselines. The residual formula and candidate grid were unchanged.

The main batch uses seeds 0 through 9 across all five datasets and two models: 100
classifier trials. All results, including losses and ties, are reported. These new
partitions reuse the same underlying datasets, including observations seen during pilot
exploration. They are protocol-frozen replications, not an independent external
confirmatory test.

Report mean AURC, paired mean change, sample standard deviation of paired changes, and
win counts. A win requires a paired difference below $-10^{-12}$; differences within
$10^{-12}$ of zero count as ties. These are reporting tolerances only: candidate
selection compares Validation AURCs directly. Overlapping random splits are dependent;
do not interpret their SD as a confidence interval or claim statistical significance
from a naive t-test. The first main seed is the preselected mechanism illustration, not
the best seed.

Record training iterations and complete-trial wall time as implementation context; do
not confuse complete-trial time with isolated online query latency. Complexity and
storage limitations are discussed separately. Claims about robustness under distribution
shift, subgroup fairness, or finite-sample risk certification are outside this protocol.

## Reproduction and evidence

```sh
uv sync --locked
uv run knowwhen run --output runs/reproduction
uv run knowwhen audit runs/reproduction
uv run knowwhen report runs/reproduction --output runs/reproduction-report
```

Use fresh output directories for every batch and report. An existing manifest or trial
is not overwritten. Each trial stores split indices, errors, validation/test scores,
chosen parameters, candidate Validation AURCs, thresholds, metrics, warnings, and
timing. The run manifest records source hashes and dependency versions. The report
replays every metric and requires the complete manifest before publishing tables. Raw
evidence remains in `runs/`; compact per-trial JSON is also copied to the report.

The executable grids and dataset/model names are defined in
[protocol.py](../src/knowwhen/protocol.py); shared Train fitting is in
[fitting.py](../src/knowwhen/fitting.py). The [citation audit](references.md)
documents method and dataset attribution. Editorial revisions preserve the
experimental choices and adaptation chronology recorded here.
