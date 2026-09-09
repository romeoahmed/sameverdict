# Citation and claim audit

Reviewed on 2026-09-09. This audit checks source identity and whether the cited claim
fits its scope. It is not an exhaustive novelty search. A source appearing in a
bibliography does not imply that its algorithm was reproduced or its theorem applies to
this implementation.

## Main paper

| Citation                        | Original record                                                                                                                                                                                                 | Claim supported and boundary                                                                                                            |
| ------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------- |
| [1] Geifman and El-Yaniv, 2017  | [Author record](https://arxiv.org/abs/1705.08500)                                                                                                                                                               | Selective prediction built on a trained network; its guarantee is not inherited here                                                    |
| [2] Geifman and El-Yaniv, 2019  | [ICML/PMLR 97](https://proceedings.mlr.press/v97/geifman19a.html)                                                                                                                                               | SelectiveNet learns rejection jointly; it is background, not an implemented comparator                                                  |
| [3] Franc, Prusa, Voracek, 2023 | [JMLR 24(11), 1–49](https://www.jmlr.org/papers/v24/21-0048.html)                                                                                                                                               | Optimal reject strategies and proper uncertainty scores; fixed-coverage ordering argument is stated explicitly                          |
| [4] Guo et al., 2017            | [ICML/PMLR 70](https://proceedings.mlr.press/v70/guo17a.html)                                                                                                                                                   | Temperature scaling; our Reference fit, bounds, and probability-derived logits are specified separately                                 |
| [5] Cattelan and Silva, 2024    | [UAI/PMLR 244, 547–584](https://proceedings.mlr.press/v244/cattelan24a.html)                                                                                                                                    | Post-hoc score choice matters; simple margins are not a reproduction of the paper's full method. First-author initials: L. F.           |
| [6] Jiang et al., 2018          | [Authors' institutional record](https://research.google/pubs/to-trust-or-not-to-trust-a-classifier/)                                                                                                            | Trust Score's local class-support idea; same-budget implementation differences are explicit                                             |
| [7–8] Digits and Covertype      | [Digits loader](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_digits.html), [Covertype loader](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.fetch_covtype.html) | Source dataset provenance; fixed Covertype subsampling is our protocol choice                                                           |
| [9] Luo et al., 2022            | [UAI/PMLR 180, 1286–1295](https://proceedings.mlr.press/v180/luo22a.html), [paper](https://proceedings.mlr.press/v180/luo22a/luo22a.pdf)                                                                        | LoRe combines feature kernels and confidence bins; local recalibration is prior work. No faithful LoRe benchmark or superiority claim   |
| [10] Zhou et al., 2025          | [ICML/PMLR 267, 79226–79253](https://proceedings.mlr.press/v267/zhou25y.html)                                                                                                                                   | Population AURC and weighted-risk viewpoint; our finite-prefix identities are derived explicitly, without claiming its convergence rate |
| [11] Traub et al., 2024         | [Author record](https://arxiv.org/abs/2407.01032), [full text](https://arxiv.org/html/2407.01032v2)                                                                                                             | AUGRC attribution; our empirical interpolation and exact tie treatment are specified                                                    |
| [12–13] Spambase and Banknote   | [UCI Spambase](https://archive.ics.uci.edu/dataset/94/spambase), [UCI Banknote](https://archive.ics.uci.edu/dataset/267/banknote+authentication)                                                                | Creator, original shape, DOI, license, and provenance; deduplicated counts are computed by this project                                 |

LoRe, AUGRC, and the added datasets have direct main-paper entries. Proceedings metadata
takes precedence over an earlier preprint year when a published paper is cited.

## Preserved research record

The [research record](research-direction.md) keeps its fourteen footnotes and negative
findings. Additional sources have narrower roles:

- Chow (1970): classical reject-option background. The [DOI](https://doi.org/10.1109/TIT.1970.1054406)
  resolves to IEEE, but publisher access remains restricted. The original review's
  archived-paper link is retained; the recorded review did not establish publisher
  full-text verification. The operative optimal-order statement also has [3].
- Stone (1977): [university-hosted original](https://websites.umich.edu/~jizhu/jizhu/wuke/Stone-AoS77.pdf)
  confirms author, title, journal, and pages 595–620. It supplies asymptotic
  nonparametric context, not consistency for the fixed candidate grid.
- James and Stein (1961): the [university course index](https://www.math.tau.ac.il/~yekutiel/eBayes/eBayes.htm)
  identifies the original work; its linked PDF timed out during the 2026-09-09 source review.
  The prior citation is retained as historical motivation. No scalar shrinkage
  dominance or James–Stein estimator claim is made.
- [Hebert-Johnson et al. (ICML 2018)](https://proceedings.mlr.press/v80/hebert-johnson18a.html)
  and [Learn then Test (first posted 2021)](https://arxiv.org/abs/2110.01052)
  define subgroup-calibration and risk-control boundaries; neither is implemented.
- [Rabanser and Papernot](https://arxiv.org/abs/2510.20242),
  [Heng and Soh](https://arxiv.org/abs/2505.15008),
  [Dadalto Câmara Gomes and Romanelli](https://proceedings.mlr.press/v286/dadalto-camara-gomes25a.html),
  and [Vardhan et al.](https://arxiv.org/abs/2605.30615) have verified author/proceedings
  records. The last three remain high-level scope comparisons; abstract access
  does not establish an implemented baseline or verify every theorem.

## Mathematical attribution

Conditional-expectation, square-expansion, monotonicity, and finite-sum identities are
elementary arguments written out in this project. They are not described as new
theorems. The empirical results are the project's own evidence and link to saved trial
records. No external citation is used as evidence that our method wins. For AUGRC, [11]
supplies the metric; the empirical interpolation convention and finite-sum formula are
stated explicitly in this project. They should not be attributed to [11] as an exact
reproduction of its estimator. The central open comparison remains faithful LoRe on
independent evaluation data.
