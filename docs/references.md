# Related work and proof sources

[Scheduling](scheduling.md) · [Serial logs](serial-logs.md) · [Power](power.md) · [Experiments and data](experiments.md)

[Curtailed inspection](#early-decisions-and-certificates) supplies the
serial baseline. Given a fixed terminal decision, stop as soon as
every possible completion gives that decision. SameVerdict asks how
far we can **batch** those purchases. Every request is paid for in full.
The cap is the serial bill on **that input** plus one allowance for the
whole run.

Three distinctions help when comparing the results below.

- The [test design](power.md) chooses what counts as evidence.
  [Scheduling](scheduling.md) preserves the chosen verdict on every input.
- A [certificate](query-order.md#the-minimum-price-of-an-exact-decision)
  describes enough answers to determine a decision. Finding those
  answers can require more purchases.
- A [log](serial-logs.md) can rule out a proposed timing distribution.
  Recovering a specific probability generally requires an order law.

## Early decisions and certificates

- Arviv et al. (2026), [Stop Guessing When to Stop Testing: Efficient Model Evaluation with Just Enough Data](https://arxiv.org/abs/2607.08522),
  use sequential tests with stopping criteria tailored to the
  evaluation goal. Here the terminal panel and rule are fixed before
  the first purchase.
- Shah and Phatak (1972), [A Simplified Form of the ASN for a Curtailed Sampling Plan](https://stat.cmu.edu/technometrics/70-79/VOL-14-04/v1404925.pdf), treat the average number of
  observations under curtailed inspection. Corlay and Enttsel (2026),
  [How Many Posterior Samples? Calibrated Stopping for Adaptive Sensing](https://arxiv.org/abs/2609.21813), Proposition 2, state the exact stopping principle for a
  fixed terminal rule. Our [scheduling question](scheduling.md#the-last-safe-endpoint)
  asks how many observations can be requested together before the next reply.
- Liu and Mande (2026), [Instance complexity of Boolean functions](https://dmtcs.episciences.org/articles/18512),
  separate certificate size from the work of finding a certificate.
  The [public-order comparison](query-order.md) uses the purchases of
  a serial reviewer as the spending reference.
- Kuboyama (2026), [How Many Labels Does Model Choice Need? Certificates and Budgets for Selective Prediction](https://arxiv.org/abs/2609.18622), shows why ranks can make agreement
  labels informative in selective prediction. Our [cancellation](sign-test.md)
  uses 0–1 loss with both classifiers predicting on every row.

## What can be reconstructed from a log?

- Artstein (1983), [Distributions of random sets and random selections](https://doi.org/10.1007/BF02762891),
  characterizes the laws obtained by choosing one point from a random
  set. See also [Molchanov, Theorem 2.6](https://www.cemmap.ac.uk/wp-content/legacy/resources/molchanov_mc/lectures_sets.pdf#page=10).
  Taking complements gives the mass required by records confined to a
  set. Our [completion intervals](serial-logs.md#which-completion-curves-are-possible)
  reduce this test to two checkpoints per interval. For finite logs
  we use [Mathlib's finite Hall theorem](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Combinatorics/Hall/Finite.lean).
- Schoot Uiterkamp (2023), [A characterization of simultaneous optimization, majorization, and (bi)submodular polyhedra](https://arxiv.org/pdf/2201.06596#page=10),
  Lemma 9, gives the general majorization result. Here the mass of
  records with any choice in a set is a submodular coverage function.
  The compatible laws form its base polyhedron by the selection
  criterion. Our [direct argument](serial-logs.md#how-far-is-a-proposed-law-from-the-log)
  moves mass within one record and exhibits a set attaining the largest
  deficit at each threshold.
- Xiong, Tan and Kutner (2002), [Computational Methods for Evaluating Sequential Tests and Post-Test Estimation via the Sufficiency Principle](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A12n45.pdf), equation (1) and §2.2.1,
  separate fixed-sample probabilities from a parameter-free conditional
  count, including hypergeometric sampling. [Serial replay](serial-logs.md#what-cancels)
  identifies the stopped histogram and counts purchases under a different
  batching policy.
- Shao (2018), [Mathematical Statistics, Stat 709, Lecture 15](https://pages.stat.wisc.edu/~shao/stat709/stat709-15.pdf#page=13), Theorem 3.13, gives the Watson–Royall
  completeness theorem. The [finite argument](serial-logs.md#when-can-we-omit-a-field)
  isolates one histogram at a time to decide whether a field can be
  dropped.
- Zagórski et al. (2021 revision), [The ATHENA Class of Risk-Limiting Ballot Polling Audits](https://arxiv.org/pdf/2008.02315#page=8), Figure 1, distinguish
  a boundary crossing on ballot 22 from the 40 ballots drawn in the
  selection-ordered audit. That distinction is essential when a
  [batch crosses the serial stop](serial-logs.md#when-the-log-determines-a-probability).

## Query costs and feedback

- Cicalese et al. (2011), [Competitive Boolean function evaluation: Beyond monotonicity, and the symmetric case](https://doi.org/10.1016/j.dam.2010.05.016), study competitive query cost.
  Gkenosis et al. (2022), [The Stochastic Boolean Function Evaluation problem for symmetric Boolean functions](https://doi.org/10.1016/j.dam.2021.12.001), minimize expected testing cost
  under independent inputs. Here a fixed histogram can make the
  answers strongly dependent.
- Nielsen, Rohwedder and Schewior (2025), [Non-Adaptive Evaluation of k-of-n Functions: Tight Gap and a Unit-Cost PTAS](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2025.26), optimize a fixed
  order of tests. Hellerstein, Liu and Schewior (2024), [Quickly Determining Who Won an Election](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2024.61),
  use rounds in which a buyer can stop partway through an ordered
  inspection. In our [deadline model](scheduling.md#the-price-of-a-deadline)
  a request commits the buyer to its entire bill.
- Yang et al. (2024), [Sequential testing in batches with resource constraints](https://doi.org/10.1016/j.eswa.2024.124858), optimize expected cost for a
  resource-constrained serial system. Tan, Xu and Nagarajan (2025),
  [A general framework for sequential batch-testing](https://doi.org/10.1016/j.orl.2025.107348), model batch costs including setup charges. Our
  [calendar problem](capacity.md#keep-one-deadline) asks for the least
  per-round capacities preserving a chosen deadline on every word.
  The [two-round comparison](scheduling.md#when-is-one-review-faster-on-every-schedule)
  holds two inputs fixed and varies the schedule.
- Gyárfás and Lehel (1985), [Covering and coloring problems for relatives of intervals](https://users.renyi.hu/~gyarfas/Cikkek/23_GyarfasLehel_CoveringAndColoringProblemsForRelativesOfIntervals.pdf), p. 167, record Gallai's
  interval theorem. It gives the [checkpoint construction](scheduling.md#how-much-feedback-is-enough)
  at constant capacity.

## Power and paired tests

- Card et al. (2020), [With Little Power Comes Great Responsibility](https://aclanthology.org/2020.emnlp-main.745/), motivate choosing a meaningful
  effect size and checking power before comparing systems.
- Berger and Sidik (2003), [Exact unconditional tests for a 2 × 2 matched-pairs design](https://doi.org/10.1191/0962280203sm312ra),
  compare conditional and unconditional tests. Sidik (2003), [Exact unconditional tests for testing non-inferiority in matched-pairs design](https://pubmed.ncbi.nlm.nih.gov/12520561/),
  considers a nonzero margin. In [our design](power.md) the margin
  counts errors saved across a fixed batch.
- Li, Liu and Goldberg (2011), [A Note on Monotonicity Assumptions for Exact Unconditional Tests in Binary Matched-pairs Designs](https://pmc.ncbi.nlm.nih.gov/articles/PMC3132212/), examine reduction to
  boundary populations. Our [boundary proof](power.md#one-sum-for-size-and-power)
  couples draws by changing the value at one ID.

## Sampling and concentration

- Hoeffding (1963), [Probability Inequalities for Sums of Bounded Random Variables](https://doi.org/10.1080/01621459.1963.10500830), Theorem 4, compares sampling with and
  without replacement. Bardenet and Maillard (2015), [Concentration inequalities for sampling without replacement](https://arxiv.org/pdf/1309.4029),
  Proposition 1.2, give the [one-sided bound](rates.md#one-deviation-bound-for-all-checkpoints)
  used for each sign.
- Charalambous et al. (2014), [Extremum Problems With Total Variation Distance and Their Applications](https://arxiv.org/abs/1301.4763),
  §IV, treat finite alphabets. The [ordering sensitivity analysis](benchmarks.md#how-much-ordering-bias-can-a-deadline-tolerate)
  holds the subset probabilities fixed. Its radius is the maximum event
  difference, half the norm in that paper.
- Chen (2005), [Proof of the best bounds in Wallis’ inequality](https://eudml.org/doc/127636), gives background on the quarter shift.
  The [suffix bound](finite-rounds.md#transfer-a-suffix-bound-to-the-whole-run)
  follows directly from consecutive central binomial masses.

## Audits

- Broadrick, Vora and Zagórski (2023), [Providence: a Flexible Round-by-Round Risk-Limiting Audit](https://www.usenix.org/conference/usenixsecurity23/presentation/broadrick), study adaptive
  round sizes, risk and workload in ballot polling. Hu et al. (2026),
  [Exact Finite-Population Sequential Auditing for Selective Release from Model-Proposed Candidate Sets](https://www.mdpi.com/2227-7390/14/18/3427), evaluate a release policy by hypergeometric recursion.
  Our [counter](benchmarks.md#counting-orders-without-simulating-them)
  holds the decision fixed and evaluates the cost of delivering it.
