# Citation and claim audit

Reviewed on 2026-09-09 against primary papers, proceedings, author records, and
official dataset records. This is a scoped overlap and attribution review, not
proof of novelty. A cited result does not automatically apply to this code.
The historical ranking manuscript and subsequent repair study are distinguished.

## Ranking manuscript

Numbers refer to the [paper bibliography](paper.md#references). Every entry has
a corresponding use in its argument or dataset description.

| Entry                           | Primary record                                                                                                                                                                                                  | Supported use and boundary                                                                                                               |
| ------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------- |
| [1] Geifman and El-Yaniv, 2017  | [Author record](https://arxiv.org/abs/1705.08500)                                                                                                                                                               | Post-hoc selective classification; its risk guarantees are not inherited                                                                 |
| [2] Geifman and El-Yaniv, 2019  | [ICML, PMLR 97](https://proceedings.mlr.press/v97/geifman19a.html)                                                                                                                                              | Joint rejection learning; background rather than an implemented comparator                                                               |
| [3] Franc, Prusa, Voracek, 2023 | [JMLR 24(11), 1–49](https://www.jmlr.org/papers/v24/21-0048.html)                                                                                                                                               | Conditional-error ordering and optimal reject strategies                                                                                 |
| [4] Guo et al., 2017            | [ICML, PMLR 70](https://proceedings.mlr.press/v70/guo17a.html)                                                                                                                                                  | Temperature scaling; Reference fit, bounded temperature and probability-derived logits are our specified choices                         |
| [5] Cattelan and Silva, 2024    | [UAI, PMLR 244, 547–584](https://proceedings.mlr.press/v244/cattelan24a.html)                                                                                                                                   | Post-hoc confidence estimation and logit normalization; simple margins do not reproduce its full method. First-author initials are L. F. |
| [6] Jiang et al., 2018          | [Authors' institutional record](https://research.google/pubs/to-trust-or-not-to-trust-a-classifier/)                                                                                                            | Trust Score's class-support distance ratio, adapted to the same Reference budget                                                         |
| [7–8] Digits, Covertype         | [Digits loader](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_digits.html), [Covertype loader](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.fetch_covtype.html) | Data provenance; Covertype's fixed stratified subset is our choice                                                                       |
| [9] Luo et al., 2022            | [UAI, PMLR 180, 1286–1295](https://proceedings.mlr.press/v180/luo22a.html)                                                                                                                                      | Feature/confidence-bin local recalibration is prior work; no historical LoRe superiority claim                                           |
| [10] Zhou et al., 2025          | [ICML, PMLR 267, 79226–79253](https://proceedings.mlr.press/v267/zhou25y.html)                                                                                                                                  | Population AURC as weighted risk; our discrete finite sums are derived separately                                                        |
| [11] Traub et al., 2024         | [NeurIPS full paper](https://proceedings.neurips.cc/paper_files/paper/2024/file/047c84ec50bd8ea29349b996fc64af4b-Paper-Conference.pdf)                                                                          | AUGRC attribution; our interpolation and exact-tie convention are explicit                                                               |
| [12–13] Spambase, Banknote      | [UCI Spambase](https://archive.ics.uci.edu/dataset/94/spambase), [UCI Banknote](https://archive.ics.uci.edu/dataset/267/banknote+authentication)                                                                | Creators, original shape, DOI and license; deduplicated counts are computed here                                                         |
| [14] Stone, 1977                | [University-hosted original](https://websites.umich.edu/~jizhu/jizhu/wuke/Stone-AoS77.pdf)                                                                                                                      | General asymptotic nonparametric context; no consistency claim for a fixed grid or arbitrary PCA geometry                                |

The conditional-expectation, square-expansion, monotonicity, and finite-sum
identities are elementary arguments written out in the project. They are not
claimed as new theorems or attributed to a paper that did not state them.
Empirical gains cite this project's evidence, never a related method's success.

## Implemented repair adaptations

The [protocol](repair-protocol.md) fixes the adaptations before fitting their
main evaluation. Formula verification and benchmark reproduction are separate.

- **LoRe:** [Luo et al.'s full paper](https://proceedings.mlr.press/v180/luo22a/luo22a.pdf)
  was checked for confidence-bin weighted accuracy and the dimension-normalized
  Laplacian kernel. Train-fitted PCA, the bandwidth grid, and empty-bin fallback
  are explicit project choices. The historical confidence-only control is not LoRe.
- **Delta-KNN:** [Heng and Soh, ICLR 2026](https://proceedings.iclr.cc/paper_files/paper/2026/file/3fe2a777282299ecb4f9e7ebb531f0ab-Paper-Conference.pdf)
  was checked for the mean-log-distance variant and sign orientation. Separate
  correct/error neighborhoods and confidence combinations are prior work. Our
  geometry, separate correct/error neighbor caps, tuning grid, and missing-group
  fallback are adaptations. The final proceedings record supersedes the earlier
  abstract-only access note for this implementation.
- **Pairing:** [McNemar, 1947](https://doi.org/10.1007/BF02295996),
  _Note on the Sampling Error of the Difference Between Correlated Proportions
  or Percentages_, Psychometrika 12, 153–157, establishes classical paired-error
  inference. The fixed-population conditional proof is supplied in this project;
  it is not claimed to follow unchanged from McNemar's original setting.
- **Finite-population testing:** [Dubnicka, 2006](https://www.tandfonline.com/doi/full/10.1080/03610920500498915),
  _Confidence Intervals for the Median of a Finite Population Based on the Sign
  Test_, establishes earlier sign-based finite-population inference. Publisher
  metadata/abstract supports this scope statement; inaccessible full text is not
  used to assert an identical formula or algorithm.
- **Concentration:** [Hoeffding, 1963, Theorem 4](https://www.cs.rpi.edu/academics/courses/spring06/random/hoefding.pdf)
  supplies the without-replacement convex-order reduction used in the KL bound.
  [Bardenet and Maillard, 2015](https://arxiv.org/abs/1309.4029) supports the
  Hoeffding–Serfling comparison. [Greene and Wellner, 2017](https://doi.org/10.3150/15-BEJ800)
  studies hypergeometric exponential bounds with sampling corrections (Bernoulli
  23(3), 1911–1950); [George's 2024 preprint](https://arxiv.org/abs/2405.06722)
  revisits practical tails and sample sizes. Those latter sources contextualize
  overlap; they are not citations for our particular endpoint proof.
- **Monte Carlo intervals:** [Clopper and Pearson, 1934](https://doi.org/10.1093/biomet/26.4.404)
  supplies the classical exact binomial interval used for controlled adoption
  counts. Publisher-indexed metadata verifies the bibliographic record; direct
  page retrieval was unsuccessful, so full-text verification is not claimed.
  Label-savings intervals instead use Hoeffding's bounded independent-variable
  inequality, with nonidentical ranges derived explicitly.

The one-tail reduction and binomial upper bound are proved in
[the theory note](repair-theory.md). They use symmetry, a probability-mass ratio,
and a fixed-sample binomial limit. The literature search did not establish
priority for those observations. The new binomial experiment narrows the evidence
for finite-population savings; it does not rename classical sign testing as a new
machine-learning paradigm.

## Research chronology and adjacent work

The [research record](research-direction.md) retains fourteen numbered sources
and the unsuccessful shrinkage hypothesis. Their roles remain distinct:

- [Chow, 1970](https://doi.org/10.1109/TIT.1970.1054406): classical rejection;
  publisher full-text access was restricted. The earlier archived-copy access
  note is retained. The operative conditional-error ordering also has Franc et al.
- [James and Stein, 1961](https://digicoll.lib.berkeley.edu/record/112898):
  _Estimation with Quadratic Loss_, Fourth Berkeley Symposium, volume I, 361–379.
  The library record and indexed [original university copy](https://www.stat.yale.edu/~hz68/619/Stein-1961.pdf)
  verify identity and the multivariate-normal scope of Section 2. Direct PDF
  retrieval failed. Our scalar plug-in shrinkage rule is not their estimator and
  inherits no dominance theorem. The symposium took place in 1960; the proceedings
  citation year is 1961.
- [Hebert-Johnson et al., ICML 2018](https://proceedings.mlr.press/v80/hebert-johnson18a.html):
  multicalibration; neighborhoods alone do not provide subgroup guarantees.
- [Learn then Test](https://arxiv.org/abs/2110.01052): posted 2021, revised 2022;
  explicit calibration/testing separation and multiplicity matter. Its guarantees
  do not apply to Validation-selected empirical thresholds without the assumptions.
- [Rabanser and Papernot](https://arxiv.org/abs/2510.20242): NeurIPS 2025 as stated
  in the authors' record; ranking and statistical contributions to the selective
  gap are established motivations.
- [Dadalto Câmara Gomes and Romanelli, UAI 2025](https://proceedings.mlr.press/v286/dadalto-camara-gomes25a.html)
  and [Vardhan et al., May 2026](https://arxiv.org/abs/2605.30615): official/author
  abstracts establish different OOD aggregation and pairwise-query settings;
  those algorithms were not reproduced here.
- [Sawade, Landwehr, Scheffer, NIPS 2012](https://papers.nips.cc/paper_files/paper/2012/hash/92fb0c6d1758261f10d052e6e2c1123c-Abstract.html):
  label-efficient active baseline/challenger comparison predates this project.
- [Active, anytime-valid risk controlling prediction sets, NeurIPS 2024](https://arxiv.org/abs/2406.10490):
  active acquisition and sequential validity are established; our fixed menu
  of looks is not an anytime-valid construction.
- [Melo, Varoquaux, Le Morvan, ICLR 2026](https://proceedings.iclr.cc/paper_files/paper/2026/file/51b3bf54f2a06c3c844b09d20b70eadb-Paper-Conference.pdf):
  grouping loss, local decision risk, audits, and cascades overlap with the motivation.
- [Policy Learning with Abstention, AISTATS 2026](https://proceedings.mlr.press/v300/sawarni26a.html):
  baseline improvement with abstention also occurs in causal policy learning.
- [Prediction-Powered Active Testing, July 2026 preprint](https://arxiv.org/abs/2607.08347):
  proxy loss residualization and active testing already overlap with the label-cost
  direction; its asymptotic inference differs from our fixed-batch test.

## Added dataset attribution

The [new-data freeze](repair-protocol.md#new-dataset-evaluation-freeze) links the
primary UCI records for MAGIC (R. Bock), HTRU2 (Robert Lyon), and Letter (David
Slate). All specify CC BY 4.0. The protocol documents label encodings, feature-only
deduplication, split changes, and task limitations. In particular, equal-cost
MAGIC error is a generic algorithm benchmark rather than a physics selection
recommendation; HTRU2's overall error does not certify minority-class safety.

Source metadata supports attribution and schema. Archive hashes establish the
exact downloaded bytes, while deduplicated sample counts come from the loader.
Neither proves broad external validity. Unavailable sources remain explicitly
limited rather than silently promoted to full-text verification.
