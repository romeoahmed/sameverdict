# Finite-batch policy audit study

This protocol fixes the population, purchase design, tests, comparisons and
outcomes before the first field screen or measurement of controlled-study
cells. The exact 16-pair and small sparse examples used to develop the test
are derivation examples. They are reported separately from this study.
The first commit containing this protocol is the design freeze. A second,
label-blind checkpoint records the geographic screen and random ranks.

## Controlled study

Use the [frozen controlled design](controlled-design.md) for all population
histograms, common ranks, acquisition schedules, allocation comparisons,
hybrid policies and reporting. Its census and opposing-sign populations are
positive and null controls. The new directional test is the prespecified
challenger. A measured win on the controlled study never selects a method
for the geographic study.

## Geographic holdout

Use the 581,012-row Covertype archive with SHA-256
`614360d0257557dd1792834a85a1cdebfadc3c4f30b011d56afee7ffb5b15771`.
Observation IDs are zero-based archive row numbers. Read the 54 predictors,
check the one-hot area columns, and drop duplicate full predictor vectors,
keeping the earliest row irrespective of label. Sort retained IDs in file
order. Within each one-based wilderness area permute them with NumPy
`default_rng(1208 + area)`. From each of areas 1 and 3 take the first 8,000
for training and the next 1,000 for a reference set. In each of areas 2
(Neota) and 4 (Cache la Poudre), take the first and second consecutive blocks
of 768 permuted IDs as separate target batches. These four disjoint batches
represent two held-out environments. Geographic proximity, shared source
models and overlapping accepted sets preclude treating trials as independent
field replications. The archive contains seven cover classes; the models
learn the labels present in the source training set. [UCI Covertype](https://archive.ics.uci.edu/dataset/31/covertype)

No fitting or calibration step receives target outcomes. Discard the four
area indicators after partitioning. Use the other 50 predictors. Use one CPU
thread and versions from the lockfile. All unspecified estimator parameters
take their library defaults. Fit the following once on the combined source
training rows, with area 1 first.

- LR uses standardization and multinomial logistic regression, at most
  1,000 iterations.
- HG uses histogram gradient boosting with 60 iterations, early stopping
  disabled and random state 17.
- MLP uses standardization and one hidden layer of 32 units, early stopping
  enabled using the estimator's source-only split, at most 400 epochs and
  random state 17.

Each model predicts its maximum-probability class. For the LOCAL selector
retain LR's class, fit a standardizer on the reference set's ten quantitative
predictors, and regress the reference LR correctness indicators on those
features by uniform 32-nearest neighbors. Average the resulting estimated
correctness and LR's maximum class probability with equal weights. All other
selectors rank by maximum class probability. For each candidate, accept
exactly the first 614 rows in descending score order, breaking ties by lower
original row ID. Order accepted maps by ID and pair exclusive IDs in that
order. This freezes matching independently of outcomes.
[Logistic regression](https://scikit-learn.org/stable/modules/generated/sklearn.linear_model.LogisticRegression.html) ·
[Histogram gradient boosting](https://scikit-learn.org/stable/modules/generated/sklearn.ensemble.HistGradientBoostingClassifier.html) ·
[Multilayer perceptron](https://scikit-learn.org/stable/modules/generated/sklearn.neural_network.MLPClassifier.html)

### Screen and freeze

Screen LR to HG, HG to LR, MLP to HG, HG to MLP, and LR to LOCAL on every
batch, at budgets 64, 128, 256 and 512. Publish all 20 proposal rows and
their 80 budget decisions with singleton count, exchange count and census
cost **before decoding target outcomes**. A primary cell must have both
strata nonempty and census cost strictly greater than its budget. Label all
other cells as mixed census, one-stratum or identical. Keep them as separate
controls. In particular the same-classifier selector has no shared prediction
disagreements by construction. Never replace an excluded candidate or batch.

Draw three independent uniform mixed-radix ranks per proposal with system
randomness before the reveal. Reuse those ranks across budgets, methods and
allocations for that proposal. Persist ranks in hexadecimal and the digest
of the complete ordered accepted maps. A frozen rank manifest supplies exact
reproduction of the study. With three ranks the field comparison describes
the realized variation; even a perfect three out of three is imprecise.

### Audits and evaluation

Use a per-candidate level of 1/20. Record unconditional retention and direct
switch, the scheduled test including the last affordable look, the terminal
test alone, the preallocated fixed-stratum test, symmetric joint with variance
allocation, and directional joint with both variance and information
allocation. For unaffordable singleton censuses the scheduled and terminal
comparators coincide at the pooled terminal test. Preserve this equality in
the table. All budgeted methods use an exact difference census when
affordable. Fit no decision threshold on the geographic study. Each row is a
standalone policy decision; choosing a winner among the five updates after
seeing its audit would require its own error control.

After the screen checkpoint, an evaluator can decode target outcomes for the
union of the accepted maps, serve atomic purchases to a separate auditor and
score every action. Independently reconstruct both frozen differences, verify
all purchases, stops and costs, and compare the difference sum with direct
accepted-error counts. Record per batch, proposal, budget, rank and method
the old/new errors, approval, actual number of labels, realized net errors
corrected and missed improvement (positive available gain on retention). Full
evaluator labels are used for oracle scoring outside the charged deployment
audit. Always retain zero, negative and census outcomes.

Report direction and magnitude for each field batch before aggregating.
Tabulate eligible positive and nonpositive proposal-budget-rank cells
separately, including approvals and missed corrections. Frequencies on fixed
alternatives describe design power only over randomized audit order; a field
frequency from three realized ranks is descriptive. Report geographic
heterogeneity separately from within-batch rank variation. No population
inference across wilderness areas, pooled significance test, or choice of
winner by observed target outcomes is prespecified.
