# Prospective validation of budgeted policy changes

**Awaiting the study owner's signature.** Step 2 starts only after the owner
signs this protocol and the code revision. No target data from either study
were acquired during development. A separate design seal fixes the batches,
policies, matching and draw schedule before target outcomes are decoded.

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

| Target population | Distinction from the forest study | Source and target split |
| --- | --- | --- |
| US Census 2018 one-year ACS person PUMS working cohort, predicting income above USD 50,000 | Binary decisions, cross-state shift and unequal costs for the two errors | Train in CA and TX. FL, NY, OH and WA each supply target batches. |
| UCI Gas Sensor Array Drift, dataset 224 | Six classes and 128 sensor features. Ten acquisition periods span 36 months on one sensor array. | Train on batches 1–5. Keep each of batches 6–10 as a separate target period. |

The five sensor periods concern a single apparatus. Both studies use the
same CPU model pipeline. [UCI dataset](https://archive.ics.uci.edu/dataset/224/gas+sensor+array+drift+dataset) · [Sensor study](https://doi.org/10.1016/j.snb.2012.01.074)

### Construct the feature-only cohorts

- **Income.** Use the official 2018 state person archives. Keep age over 16,
  usual hours worked per week above zero and person weight at least one.
  The standard Folktables income cohort also filters on income above USD 100.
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
| LR at 65% vs forest at 85% | Buy individual IDs uniformly from shared disagreements, outgoing and incoming IDs. At rejection cost 1/4, compare the single-price `anytime` and `terminal` audits under the losses below. |
| Forest at 65% vs the **same forest** at 85% | Apply both audits to the same threshold change in each direction. The top-65% set nests inside the top-85% set, with identical predictions on shared accepts. Under 0–1 loss all changed rows have width one, so each nonempty case exercises the exact two-point methods. |

Use 0–1 loss on both datasets. For both unequal-coverage comparisons on
income, also charge one for a missed positive, one third for a false
positive and zero for a correct classification. Reuse exactly the same
classes and acceptance maps ranked by maximum class probability. Seal each
design's shifted support. Under asymmetric loss a single threshold change
can contain both width-one and width-one-third rows.

For the equal-coverage comparisons, the sign of the reduction in accepted
errors equals the sign of the change in total loss at any common rejection
cost. For unequal coverage the decision is the sign of the reduction in
total loss, divided by the **entire batch size** for the reported mean.
Show both coverages and their accepted error rates. Define a strict
improvement as positive total gain. Ties retain the incumbent.

For individual purchases, subtract each changed row's minimum attainable
gain. The null cap is the negative sum of these minima. A row with
constant gain contributes its full gain here and stays out of the paid pool.
Let $N$ count only positive-width rows. If $N=0$, approve exactly when the
cap is negative, with zero labels. Otherwise round the cap down to the
common gain lattice. At equal coverage every centering price $c\in(0,1)$ cancels. The outgoing shifted
gain is $e_0-\min e_0$, the incoming shifted gain is $\max e_1-e_1$,
and the two groups have equal size, so their total null cap is independent
of $c$ as well.

The two methods share the frozen permutation. At a single fixed look,
`terminal` uses the exact hypergeometric tail for a global two-point
support and the row-width majorization bound otherwise. Under `anytime`,
two-point rows use the one-sided finite-urn Laplace likelihood ratio.
Other supports use five equally funded stakes, 1/16, 1/8, 1/4, 1/2 and 3/4,
with the current remaining mean bound. The anytime audit checks the exact range
of the final total after each purchase. The terminal audit checks it at its
single look, preventing approval of a known tie or loss. A forced decision can cost zero. With census funding
the terminal design buys every remaining difference; the anytime design
may end that census early on an exact sign. Otherwise a sequential approval
requires a forced positive gain or capital at least 20. Record actual labels
including exact retentions. [Definitions and proofs](policy-loss.md)

For the supplementary fixed three-stratum diagnostic, require 0–1 loss and
$8<N\le24$ informative IDs. Use **exactly $B_{\rm diag}=8$ labels**. Give
each nonempty stratum one draw. Allocate each remaining draw to the
unexhausted stratum maximizing `size / (current count + 1)`, with ties in
S, O, I order. Draw within each stratum without replacement. Report the
number of eligible cases even when zero.

The primary equal-coverage analysis requires shared disagreements and at
least one exchange, with the difference census above budget. The primary
unequal-coverage analysis requires different accepted counts and $N>B$.
Keep one-stratum, affordable, identical, short and ineligible cases in the screen and any feasible secondary analyses. No sign, gain size or
observed approval enters eligibility.

## Label isolation and reproducibility

1. **Methods seal.** Sign the reviewed protocol, implementations and lockfile.
   Run independent null enumeration and wheel checks.
2. **Feature-only screen.** After approval, test the training and screening
   pipeline on synthetic archives with deliberately unreadable target labels.
   Once that test passes, an evaluator acquires the named
   releases, hashes each original compressed archive and each consumed member
   with SHA-256 and records the canonical source URL, release and retrieval
   date. Raw outcome columns or tokens remain in evaluator custody. Its
   projector parses only allowlisted features and IDs for target rows. Release
   source labels only for the prescribed training IDs. Neither models nor
   matching can access target labels, their missingness or class frequencies.
   A repeat run must match the manifest before revealing any target outcome.
3. **Design seal.** Fix the batches, policy maps and candidate grid. Generate
   one study-wide master key with `secrets.token_hex(32)`. Derive each random
   matching once per batch and candidate pair and invert it for the reverse
   switch. Sign the ID selections, model settings, predictions, exclusions,
   score ties, map digests, matches, gain supports, method settings and
   eligibility at each budget. Include the informative ID list, widths, shifted cap,
   two-point flag, master key (64 lowercase hex characters, 32 bytes of
   entropy), code revision and domain schema below. The audit worker receives
   labels only through the evaluator's ledger.
4. **Reveal and verify.** Evaluator keeps purchases, decisions and budgets
   for all 512 ranks. It separately decodes eligible target truth to compute
   realized loss and verify every transcript against the signed design.
   A missing required outcome, digest mismatch or unreproducible prediction
   stops the affected dataset and is reported. Preserve partial failures
   without substituting targets or modifying policies. Keep raw income
   records and individual predictions local. Publish reproducible hashes,
   code and aggregate results.

### Draw schedule

Use `derive_rank(master, domain, factorial(N))` and the package permutation
decoder. Domains are UTF-8 compact JSON arrays without spaces. Represent a
batch by the dataset string, target state or integer sensor period, and a
zero-based block number. Use the following arrays, with integer sizes and
repetitions $j=0,\ldots,511$.

| Purpose | Domain array |
| --- | --- |
| Audit on $N$ units | `["draw",dataset,target,block,N,j]` |
| Random matching of $r$ exchanges in the equal-coverage design | `["match",dataset,target,block,"LR80-RF80",r]` |
| Supplementary stratum of size $n_h$ | `["stratum",dataset,target,block,direction,h,n_h,j]`, with `direction` the two policy names in old/new order as a JSON array (e.g. `["LR65","RF85"]`), and `h` one of `"S","O","I"`. |

In the matching domain permute the ascending incoming IDs against ascending
outgoing IDs in the LR-to-forest direction. In the draw domain use the paired
decoder for paired designs and the single-urn decoder for Chow. Equal sizes
share the rank across methods, budgets and directions; different sizes share
only the repetition index. Store the master and domains instead of rank lists.

The byte prefix is ASCII `knowwhen.rank.v1` followed by NUL, the decoded
32-byte key, the domain length in eight bytes, the domain bytes,
the limit encoding length in eight bytes, and the unsigned limit in that many bytes.
Integers use big-endian order. Let $k$ be the bit length of the positive
limit and $d=\lceil k/8\rceil$. Append the ASCII decimal retry number
starting at `0` to the prefix, take $d$ bytes of SHAKE256, keep the low
$k$ bits and accept the first integer below the limit. This rejection step
is uniform for independent uniform XOF blocks. The actual schedule is a
deterministic pseudorandom expansion. A 256-bit seed has at most
$2^{256}$ schedules; it cannot supply information-theoretically independent
uniform ranks on arbitrary factorial spaces. The finite-batch proofs assume
uniform sampling, and the Monte Carlo intervals below use the ideal
independent-draw model. [SHAKE specification](https://csrc.nist.gov/pubs/fips/202/final) · [Reference implementation](../src/knowwhen/sampling.py)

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

For the unequal-coverage comparison, show the threshold-only and cross-model
switches side by side within dataset, domain, loss, budget and direction
of coverage change. Report their gain, support type, approval and cost.
The comparison measures switching decisions on two distinct candidate pairs;
it does not identify a model effect at fixed membership.

Under that randomization model, for an individual cell report two-sided 95% Clopper–Pearson intervals for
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

### Signature gate

The cohorts, four directional unequal-coverage candidates per dataset and
loss, budgets, rank count and primary contrasts above are settled. The
outstanding action is the study owner's signature on the methods and
protocol. The design seal follows feature screening. Version any amendments
before acquisition and identify any analyses introduced after outcome reveal.
