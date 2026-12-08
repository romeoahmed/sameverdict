# Prospective validation of budgeted policy changes

**Draft for review.** The proposed experiments have no target results.
Only source documentation and benchmark definitions were consulted. Approval
of the design and a signed protocol and code revision precede data acquisition.
A second, outcome-blind checkpoint freezes the actual batches, policies and
draws. The results at `v0.2.0` and the synthetic examples used to design the
methods are development evidence.

## Questions and populations

1. At equal coverage, does the exploratory one-dimensional sign test again
   approve more beneficial switches than its two-stratum counterpart on the
   same uniform purchases? How many labels and switches does it trade for a
   single terminal look?
2. At equal coverage, does matching by predicted difficulty change approval
   or cost compared with ID matching, random matching and individual purchases?
3. When coverage changes, can a uniform audit of individual decisions certify
   lower mean loss, including under asymmetric error costs? Compare a
   sequential bet and a single endpoint on exactly the same offered labels.

| Target population | Distinction from the forest study | Proposed split |
| --- | --- | --- |
| US Census 2018 one-year ACS person PUMS, income above $50,000 | Binary decisions, cross-state shift and unequal costs for the two errors | Train in CA and TX. FL, NY, OH and WA each supply target batches. |
| UCI Gas Sensor Array Drift, dataset 224 | Six classes and 128 sensor features. Ten acquisition periods span 36 months on one sensor array. | Train on batches 1–5. Keep each of batches 6–10 as a separate target period. |

These two studies fit a single CPU pipeline. FMoW-WILDS would add an image
encoder and roughly 54 GB of compressed imagery. The sensor benchmark tests
high-dimensional multiclass temporal drift within the existing budget. Its
five target periods all concern the same apparatus. [UCI dataset](https://archive.ics.uci.edu/dataset/224/gas+sensor+array+drift+dataset) · [Source study](https://doi.org/10.1016/j.snb.2012.01.074) · [FMoW version and size](https://github.com/p-lambda/wilds/blob/main/wilds/datasets/fmow_dataset.py)

### Construct the feature-only cohorts

- **Income.** Use the official 2018 state person archives. Keep age over 16,
  usual hours worked per week above zero and person weight at least one.
  The standard Folktables income cohort also filters on income above $100.
  Omit that outcome-dependent filter in every domain. This defines a new
  working-person cohort. The evaluator alone derives the binary outcome
  from raw `PINCP > 50000`. Treat the fixed batch as unweighted individuals.
  Freeze the predictor order as AGEP, COW, SCHL, MAR, OCCP, POBP, RELP,
  WKHP, SEX, RAC1P. Require nonmissing age, hours
  and weight for eligibility. Encode other missing categorical values as a
  distinct category. ID is the tuple (state, SERIALNO, SPORDER). Represent each eligible housing record by the person with the lowest
  hashed ID. The resulting unweighted cohort represents one person per
  eligible serial number.
  [Census data access](https://www.census.gov/programs-surveys/acs/microdata/access/2018.html) · [2018 PUMS dictionary](https://www.census.gov/programs-surveys/acs/microdata/documentation/2018.html) · [Folktables task definition](https://github.com/socialfoundations/folktables/blob/main/folktables/acs.py)
- **Sensor.** Use the numbered batch files of UCI 224. ID is the pair
  (batch number, one-based original line). Decode only the indexed predictor
  tokens on the feature side. Require 128 finite numeric predictors, filling
  absent sparse indices with zero and rejecting repeated or out-of-range
  indices. The leading class token stays with the evaluator. Collapse exact
  duplicate numeric feature vectors across all periods in chronological ID
  order, retaining the earliest. Report duplicate counts by period.
- Use ascending SHA-256 of the UTF-8 compact JSON array
  `["knowwhen-v03", dataset, ...id]`, then ID for ties. Use dataset strings
  `acs2018` and `uci224`, ACS state postal code and SERIALNO as strings,
  SPORDER and both sensor ID components as integers. For ACS, rank eligible
  housing records separately by the hash of `["knowwhen-v03-household", state,
  SERIALNO]`, breaking ties by serial number. The sampling order then depends only on the housing-record ID.
  Take the first 8,000 eligible housing records per source state. Use all retained source sensor rows. Repeated ACS IDs or unequal
  feature vectors for one ID are input errors. Report cross-domain identical
  predictor vectors in ACS. Different people can have the same covariates.
- In each target state or period take up to the first 1,024 retained IDs by
  housing-record hash (income) or row hash (sensor). Use consecutive blocks of 512, keeping a final partial block of at
  least 128. Report smaller remainders, invalid inputs and short source
  domains. Use the available source rows in a short domain. Keep geographic
  and temporal domain names in every table. Within each batch map original IDs
  in lexicographic order to consecutive integer IDs for the audit.

### Fit and freeze

Use the same two source-trained scikit-learn models in both studies.
For income use standardized age and hours plus one-hot categories for the
other eight predictors (`handle_unknown="ignore"`). Standardize all sensor
features. Fit each transformer on the source rows. Fit logistic regression
with L2 regularization, C=1, lbfgs and 2,000 iterations, and a random forest
with 128 trees, minimum leaf size 5, square-root feature sampling, seed 17,
one thread and other locked-version defaults. Stop on a fit or convergence
error and record the affected dataset. The experimental lockfile, feature
column order and serialized class order are part of the protocol revision.

For each row take the most probable class (lowest class code wins ties).
Its predicted probability ranks acceptance. One minus that probability
supplies the predicted-error score for matching. Select the top floor of the requested coverage times batch size,
breaking score ties by ID. A target feature can influence membership through
this batch ranking. Every fitted parameter comes from source data.

## Candidate and method grid

Use both directions of each of the following comparisons, reversing the
entire pair of frozen policies, including their coverage. Budgets are 32,
64 and 128 labels. Every method has a fresh balance, level 1/20 and one
candidate. Retain and unconditional switch give zero-query controls.

| Design | Target and comparisons |
| --- | --- |
| LR at 80% vs forest at 80%, 0–1 errors | Shared-ID and exchange audit from `v0.2.0`. On ID matching, compare `pooled-sign`, `directional` with pooled allocation, and the forced pooled single endpoint (`pooled`), using identical offered units. Report the default `terminal` separately. Include `rate` with its original 3/4 sign weight and pooled allocation for prospective replication. Set `binary=True` on income only. |
| Same equal-coverage policies, matching comparison | Pair by ascending ID, by a single uniformly randomized bijection frozen per batch, or by matching ranks of outgoing and incoming predicted error probabilities, breaking ties by ID. Apply `pooled-sign` and the pooled endpoint to each. Also use individual uniform purchases with centering constant 1/2 and the two bounded tests below. Report realized paired error covariance after reveal. |
| LR at 65% vs forest at 85% | Buy individual IDs uniformly from shared disagreements, outgoing and incoming IDs. At rejection cost 1/4, compare the one-dimensional bounded mixture at every purchase with the fixed bounded endpoint. First use 0–1 classification loss on both datasets. On income also use loss 1 for a missed positive and 1/3 for a false positive. Correct decisions cost zero. |

For the equal-coverage comparisons, the sign of the reduction in accepted
errors equals the sign of the change in total loss at any common rejection
cost. For unequal coverage the decision is the sign of the reduction in
total loss, divided by the **entire batch size** for the reported mean.
Show both coverages and their accepted error rates. Define a strict
improvement as positive total gain. Ties retain the incumbent.

For individual purchases subtract each ID’s minimum feasible gain and shift
the null total by the same known sum. Round this upper cap down to the
common rational gain lattice. Use this cap and support in both tests. The anytime mixture puts equal initial capital on four fixed fractions
(1/4, 1/2, 3/4, 1) of the safe stake. The fixed bounded endpoint uses the
convex tail bound, or the hypergeometric tail when all shifted gains are known
to lie at the two endpoints. The implementation to be sealed uses exact rational arithmetic.
The anytime audit may stop at its first crossing. The
endpoint tests once after the affordable draws. If all differences fit,
conduct their census. Report the exact fixed-count three-stratum endpoint
as a small-population diagnostic wherever there are at most 24 changed IDs,
0–1 loss, and a supplementary budget of eight below census. Give each
nonempty stratum one draw then allocate remaining draws one at a time to the
largest ratio `size / (current count + 1)` among unexhausted
strata, breaking ties in S, O, I order. Sample independently without
replacement in each stratum. Report the count of qualifying cases, including
zero. The large-batch bounded terminal comparison remains available on every
primary cell.

The primary equal-coverage analysis requires shared disagreements and at
least one exchange, with the difference census above budget. The primary
unequal-coverage analysis requires different accepted counts and above-budget
census. Keep one-stratum, affordable, identical, short and ineligible cases
in the screen and any feasible secondary analyses. No sign, gain size or
observed approval enters eligibility.

## Label isolation and reproducibility

1. **Methods seal.** Sign the reviewed protocol, implementations and lockfile.
   Test training and screening on synthetic archives with deliberately
   unreadable target label fields. Run independent null enumeration and
   wheel checks. No new target data are needed for this checkpoint.
2. **Feature-only screen.** After approval, an evaluator acquires the named
   releases, hashes each original compressed archive and each consumed member
   with SHA-256 and records the canonical source URL, release and retrieval
   date. Raw outcome columns or tokens remain in evaluator custody. Its
   projector parses only allowlisted features and IDs for target rows. Release
   source labels only for the prescribed training IDs. Neither models nor
   matching can access target labels, their missingness or class frequencies.
   A repeat run must match the manifest before revealing any target outcome.
3. **Design seal.** Sign the trace of all source and target ID selections,
   model settings and predictions, cohort exclusions, score ties, accepted
   maps, matches, gain supports, method settings and screens by budget.
   Include file hashes with archived canonical serialization. Freeze one
   random matching independently of audit draws and share its inverse for
   the reverse switch. Draw **512 independent uniform permutation ranks with
   replacement** per design size and batch using exact rejection sampling
   (for example `secrets.randbelow(N!)`), save hexadecimal ranks. Within a
   batch reuse a rank list at equal population size across methods, budgets
   and directions. Across different populations this couples repetition
   indices only. For fixed independent strata, freeze independent uniform
   within-stratum permutations per repetition. All draw randomness is
   independent of labels. Each stopping decision can depend only on the
   completed purchases. The evaluator releases only charged label requests.
4. **Reveal and verify.** Evaluator keeps purchases, decisions and budgets
   for all 512 ranks. It separately decodes eligible target truth to compute
   realized loss and verify every transcript against the signed design.
   A missing required outcome, digest mismatch or unreproducible prediction
   stops the affected dataset and is reported. Preserve partial failures
   without substituting targets or modifying policies. Keep raw income
   records and individual predictions local. Publish reproducible hashes,
   code and aggregate results.

## Estimands and reporting

For every candidate and budget give signed gain, approval fraction, average
labels including nonapprovals, realized net gain, missed positive gain and
false approval (adoption at gain ≤ 0). Show estimates separately by gain
sign. Report the paired approval differences and paired label savings for
the three questions above, including all discordant decisions. Aggregate
by giving eligible candidate–budget cells equal weight within each dataset,
then show each state or sensor period separately. An empty sign subgroup
has no estimate. Do not pool the datasets into a ranking.

For the prospective replication, report the difference in approval rates
(`pooled-sign` minus pooled-allocation `directional`) on positive primary
cells and the cost difference across **all** primary cells. For the terminal
tradeoff report the same two contrasts against `pooled`. A positive approval
difference on both datasets replicates the observed direction descriptively.
Report zeros, sign reversals and uncertainty either way.

For an individual cell, report two-sided 95% Clopper–Pearson intervals for
approval over ranks. With 512 independent ranks the largest marginal Monte
Carlo standard error is 2.21 percentage points. For a paired difference,
form one contrast per repetition, also averaging cells within repetition for
the dataset summary. A conservative 95% interval for its expectation is the
sample mean plus or minus the known range width times
`sqrt(log(40)/(2*512))`, intersected with the admissible range. The width is
2 for an approval difference and at most twice the largest budget for label
savings. These are pointwise randomization intervals conditional on the
frozen batches and matching. Reverse switches, alternative budgets and ranks
reuse people or measurements. The fixed-batch approval guarantee applies
per prespecified candidate. Each method is evaluated as a separate
deployment decision. Complete every registered cell, including zero approvals and
adverse shifts. No stopping or method selection uses interim results.

### Decisions for protocol review

1. Confirm the income cohort, source states and four target states, and the
   five held-out sensor periods for the second dataset.
2. Confirm the 65% and 85% unequal coverages, rejection price of 1/4 and
   asymmetric income loss.
3. Confirm budgets of 32, 64 and 128, the 512 ranks and the primary
   uniform-draw comparisons.

Version any amendments before acquisition. Record any changes after target
reveal as exploratory.
