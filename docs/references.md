# Related work and proof sources

[Overview](../README.md) · [Scheduling](theory.md) · [Power](design.md) · [Rounds](rounds.md)

[Curtailed inspection](theory.md#the-last-safe-endpoint) stops when
all completions agree. We ask how many labels a buyer can request
**before seeing any answers in a batch** while staying within a fixed
allowance above the serial cost on each input.

## Early decisions and certificates

- D. K. Shah and A. G. Phatak,
  [A Simplified Form of the ASN for a Curtailed Sampling Plan](https://stat.cmu.edu/technometrics/70-79/VOL-14-04/v1404925.pdf),
  _Technometrics_ 14 (1972), 925–929. A classical calculation of the
  average sample number under curtailed inspection.
- Vincent Corlay and Andriy Enttsel,
  [How Many Posterior Samples? Calibrated Stopping for Adaptive Sensing](https://arxiv.org/abs/2609.21813),
  preprint (2026). Proposition 2 states exact curtailment for a fixed
  terminal rule and preservation of its operating characteristics.
- Alison Hsiang-Hsuan Liu and Nikhil S. Mande,
  [Instance complexity of Boolean functions](https://doi.org/10.46298/dmtcs.15917),
  _Discrete Mathematics & Theoretical Computer Science_ 28 (2026).
  The distinction between a short certificate and the work of finding
  one is central to the [cost comparison](query-order.md#the-minimum-price-of-an-exact-decision).
- Tetsuji Kuboyama,
  [How Many Labels Does Model Choice Need? Certificates and Budgets for Selective Prediction](https://arxiv.org/abs/2609.18622),
  preprint (2026). Under selective prediction, ranks can make labels
  on agreement rows informative. The [cancellation argument](sign-test.md)
  here uses 0–1 loss at full coverage.

## Query costs and feedback

- Ferdinando Cicalese, Travis Gagie, Eduardo Laber and Martin Milanič,
  [Competitive Boolean function evaluation: Beyond monotonicity, and the symmetric case](https://doi.org/10.1016/j.dam.2010.05.016),
  _Discrete Applied Mathematics_ 159 (2011), 1070–1078. Studies
  competitive query costs, including symmetric Boolean rules.
- Dimitrios Gkenosis, Nathaniel Grammel, Lisa Hellerstein and Devorah Kletenik,
  [The Stochastic Boolean Function Evaluation problem for symmetric Boolean functions](https://doi.org/10.1016/j.dam.2021.12.001),
  _Discrete Applied Mathematics_ 309 (2022), 269–277. Minimizes
  expected test cost given independent input distributions.
- Lisa Hellerstein, Devorah Kletenik, Naifeng Liu and R. Teal Witter,
  [Adaptivity Gaps for the Stochastic Boolean Function Evaluation Problem](https://doi.org/10.1007/978-3-031-18367-6_10),
  WAOA (2022). Compares adaptive queries with a fixed order of tests.
  Here even the adaptive prefix buyer keeps a fixed order and changes
  the batch boundaries.
- Lisa Hellerstein, Naifeng Liu and Kevin Schewior,
  [Quickly Determining Who Won an Election](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2024.61),
  ITCS (2024). Theorem 4 gives a two-round approximation for absolute
  majority. A round permits stopping during an ordered inspection.
  In SameVerdict the buyer pays for the entire request up front.
- Thomas Erlebach, Michael Hoffmann and Murilo Santos de Lima,
  [Round-Competitive Algorithms for Uncertainty Problems with Parallel Queries](https://link.springer.com/article/10.1007/s00453-022-01035-6),
  _Algorithmica_ 85 (2023), 406–443. Compares rounds of parallel
  queries to an instance-specific optimum.
- Rayen Tan, Alex Xu and Viswanath Nagarajan,
  [A general framework for sequential batch-testing](https://doi.org/10.1016/j.orl.2025.107348),
  _Operations Research Letters_ 63 (2025), 107348. Models costs of
  forming and running batches, including setup charges.
- András Gyárfás and Jenő Lehel,
  [Covering and coloring problems for relatives of intervals](https://users.renyi.hu/~gyarfas/Cikkek/23_GyarfasLehel_CoveringAndColoringProblemsForRelativesOfIntervals.pdf),
  _Discrete Mathematics_ 55 (1985), 167–180. Page 167 records Gallai’s
  interval theorem, used for [constant-capacity checkpoints](theory.md#how-much-feedback-is-enough).

## Power and paired tests

- Dallas Card et al.,
  [With Little Power Comes Great Responsibility](https://aclanthology.org/2020.emnlp-main.745/),
  EMNLP (2020). Motivates checking power at a meaningful improvement
  before comparing systems.
- R. L. Berger and K. Sidik,
  [Exact unconditional tests for a 2 × 2 matched-pairs design](https://pubmed.ncbi.nlm.nih.gov/12665205/),
  _Statistical Methods in Medical Research_ 12 (2003), 91–108. Compares
  conditional and unconditional tests for paired binary outcomes.
- Kurex Sidik,
  [Exact unconditional tests for testing non-inferiority in matched-pairs design](https://pubmed.ncbi.nlm.nih.gov/12520561/),
  _Statistics in Medicine_ 22 (2003), 265–278. Treats a nonzero
  noninferiority margin. Our margin is a net number of errors saved on
  a fixed batch, with approval on the superiority side.
- Xiaochun Li, Mengling Liu and Judith D. Goldberg,
  [A Note on Monotonicity Assumptions for Exact Unconditional Tests in Binary Matched-pairs Designs](https://pmc.ncbi.nlm.nih.gov/articles/PMC3132212/),
  _Biometrics_ 67 (2011), 1666–1668. Examines when monotonicity permits
  reduction to a boundary. The [finite-population proof](design.md#one-sum-for-size-and-power)
  couples the same sampled IDs under a change to one vote.

## Sampling and concentration

- Wassily Hoeffding,
  [Probability Inequalities for Sums of Bounded Random Variables](https://doi.org/10.1080/01621459.1963.10500830),
  _Journal of the American Statistical Association_ 58 (1963), 13–30.
  Gives the bounded-sum inequality and the sampling comparison in
  Theorem 4.
- Rémi Bardenet and Odalric-Ambrym Maillard,
  [Concentration inequalities for sampling without replacement](https://arxiv.org/pdf/1309.4029),
  _Bernoulli_ 21 (2015), 1361–1385. Proposition 1.2 states the
  [one-sided bound used for each sign](rounds.md#one-deviation-bound-for-all-checkpoints).
- Charalambos D. Charalambous, Ioannis Tzortzis, Sergey Loyka and Themistoklis Charalambous,
  [Extremum Problems With Total Variation Distance and Their Applications](https://doi.org/10.1109/TAC.2014.2321951),
  _IEEE Transactions on Automatic Control_ 59 (2014), 2353–2368.
  Section IV treats finite alphabets. Our [order sensitivity calculation](protocol.md#how-much-ordering-bias-can-a-deadline-tolerate)
  preserves each subset's probability and uses the maximum event
  difference as the radius, half the norm used in the paper.
- Chao-Ping Chen,
  [Proof of the best bounds in Wallis’ inequality](https://eudml.org/doc/127636),
  _General Mathematics_ 13 (2005), 117–120. For background on the
  quarter shift in Wallis bounds. The [suffix comparison](finite-rounds.md#transfer-a-suffix-bound-to-the-whole-run)
  needs only a ratio of consecutive central binomial masses.

## Finite-population audits

- Jan-Christoph Klie, Juan Haladjian, Marc Kirchner and Rahul Nair,
  [On Efficient and Statistical Quality Estimation for Data Annotation](https://aclanthology.org/2024.acl-long.837/),
  ACL (2024). Applies acceptance sampling to annotation quality.
- Yusheng Hu, Zhiyuan Zhou, Yongfeng Zhu and Kewei Liang,
  [Exact Finite-Population Sequential Auditing for Selective Release from Model-Proposed Candidate Sets](https://doi.org/10.3390/math14183427),
  _Mathematics_ 14 (2026), 3427. Evaluates a release policy by
  hypergeometric recursion. Here the [exact evaluator](protocol.md)
  counts rounds and purchases for a decision fixed before sampling.
