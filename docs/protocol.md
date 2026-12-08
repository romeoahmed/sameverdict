# Frozen equal-coverage study protocol

This protocol fixes the population, purchase design, tests, comparisons and
outcomes before the first field screen or measurement of controlled-study
cells. The exact 16-pair and small sparse examples used to develop the test
are derivation examples. They are reported separately from this study.
The original protocol and controlled design are sealed in commit `cc17463`.
The label-blind screening table and rank manifest were sealed in `0977640`.
The controlled and geographic designs are collected here.

## Controlled study

### Populations and budgets

Use 24 shared multiclass disagreements and 24 exchanges. A shared unit costs
one label and an exchange costs two. Each policy accepts 48 IDs. The table
gives counts of positive, negative and zero unit gains, in that order.

| Population | Shared | Exchange | Total gain |
| --- | --- | --- | ---: |
| Opposing, shared positive | 24, 0, 0 | 0, 24, 0 | 0 |
| Opposing, exchange positive | 0, 24, 0 | 24, 0, 0 | 0 |
| Sparse, shared-led | 8, 0, 16 | 2, 1, 21 | 9 |
| Sparse, exchange-led | 2, 1, 21 | 8, 0, 16 | 9 |
| Strong | 21, 2, 1 | 21, 2, 1 | 38 |
| Moderate | 15, 9, 0 | 15, 9, 0 | 12 |

Use budgets 16, 36, 55 and 72 at level 1/20. The first budget cannot census
the shared stratum. The third leaves an odd balance after that census. The
fourth covers every difference. Within each layer assign the table's signs
in positive, negative, zero blocks to indices 0 through 23 ordered by the
SHA-256 digest of the ASCII text `controlled-v2/{layer}/{index}`, with layers
`S` and `P`. This assignment fixes one reproducible ordering for prefix
evaluation. No score or rule sees the assigned sign.

Generate 128 pseudorandom audit ranks with replacement from Python
`Random(20261208).randrange(48!)`. Reuse the same list for all cells and
methods. A rank supplies independent uniform relative orders and an
independent uniform interleaving. These repetitions measure audit-order
variation on the same constructed batch. They do not represent independent
populations. Archive rank, approval, cost and corrections per run locally.
Report the full cell counts, cost totals and correction totals, from which
all reported means can be recovered.

### Comparisons

1. **Test and schedule with a common acquisition design.** At budgets at
   least 24, take shared units first, then exchanges. At 16 use the uniform
   pooled order with the two-label balance rule. Compare old doubling,
   doubling plus the final affordable check, terminal-only, symmetric joint
   and directional joint. The anytime tests use these same offered draws
   and can stop earlier. At the census budget all whole-policy methods use
   the census. Report the fixed stratified design separately because it has
   its own acquisition rule.
2. **Allocation at a common test.** Use the directional joint test with
   shared-first, proportional, variance-reduction and evidence-directed
   allocation. Keep the rank and level identical. Reuse a row across
   comparisons when the design and method agree. No allocator is selected
   retrospectively for the field study.
3. **Deployment action.** Freeze the order S0, P0, S1, P1, ..., S23, P23.
   For a fixed prefix, precompute the greatest affordable length in that
   order. For the label-selected hybrid, inspect the same units and deploy
   the earliest best completed prefix including length zero. For a family
   certificate use the proportional directional audit transcript with
   predeclared lengths 12, 24 and 48, apply the symmetric prefix test at
   1/60 to each incomplete member, and choose the largest eligible length.
   Census-positive members are eligible exactly. Charge the source audit
   once to this standalone action. For historical and scientific comparison
   keep the baseline (zero cost, zero gain) and unconditional whole switch
   (zero audit cost, true whole gain). These actions are separate decisions.

Record adoption frequency, mean actual labels, mean net corrected accepted
errors and false deployments per design. A false deployment selects a
nonempty policy with true gain at most zero. For whole policies on positive
populations, adoption frequency is power. For hybrids, evaluate the gain
of the selected prefix; a beneficial prefix can exist under a whole-policy
null. Keep all zero-approval cells and ties. For stochastic comparisons
use paired ranks and describe Monte Carlo variability without generalizing
to other populations. With 128 ranks the worst-case marginal Monte Carlo
standard error for a proportion is 0.045.

### Calibration and checks

Compute exact whole-policy error on the opposing populations in addition to
rank frequencies. Within-stratum signs there are deterministic. For pooled
orders integrate the next layer's exact remaining proportion, tracking
counts, cost, and previous nonrejection at scheduled looks. Whole-policy
direct switches are descriptive controls outside the certified family.
Cross-check every distinct deterministic prefix result and a prespecified
rank (the first) in each stochastic cell against the independent replay.
The smaller tests separately enumerate alternative and null populations.
The constructed effects and protocol choices support mechanism comparisons,
not claims of frequency or effect size under field conditions.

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
