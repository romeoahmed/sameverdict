# Documentation and evidence

KnowWhen studies when local error evidence improves the acceptance ordering of a
fixed classifier. Read the paper for the consolidated argument, the research
record for its development, and the protocols for the exact experimental choices.

## Reading paths

| Purpose                                                             | Document                                                       |
| ------------------------------------------------------------------- | -------------------------------------------------------------- |
| Understand the method, mathematics, and results                     | [Paper](paper.md)                                              |
| Follow hypotheses, negative findings, and subsequent interpretation | [Research record](research-direction.md)                       |
| Check original experimental choices                                 | [Original protocol](protocol.md)                               |
| Check additional datasets and locality/shrinkage controls           | [Extension protocol](extension-protocol.md)                    |
| Verify external claims and citation scope                           | [Citation audit](references.md)                                |
| Reproduce results or understand provenance limits                   | [Reproducibility](reproducibility.md)                          |
| Modify the implementation                                           | [Architecture](architecture.md), [development](development.md) |

## Evidence sets

| Evidence              | Scope                                                                                       | Read first                                                                                             |
| --------------------- | ------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------ |
| `results/`            | Five datasets, two models, ten seeds; 100 trials                                            | [Summary](results/README.md), [operating points](results/operating-points.md)                          |
| `extension-results/`  | Seven datasets and additional selectors; 140 trials including the original 100 combinations | [Summary](extension-results/README.md), [diagnostics](extension-results/diagnostics.md)                |
| `projection-results/` | Deterministic oracle illustration; not fitted-classifier evidence                           | [Figure](projection-results/projection.png), [numeric calculation](projection-results/projection.json) |

The extension repeats the original dataset/model/seed combinations and adds 40 on
Spambase and Banknote. These are not 240 independent observations. Repeated splits
also share samples within each dataset. The projection calculation adds no
independent benchmark trials.

## Interpret the reports

- **AURC** averages conditional error over nonempty ranked prefixes; lower is better.
  It is the Validation objective for local hyperparameter selection.
- **AUGRC** integrates unconditional accepted-error mass. It is a secondary extension
  endpoint, with the empirical interpolation convention defined in the paper.
- **Paired delta** compares methods within the same fitted-classifier trial. Its
  reported SD describes variation across overlapping splits, not a confidence interval.
- **Wins/ties/losses** use unrounded differences and a reporting tolerance of
  $10^{-12}$. Printed values can coincide while the unrounded values differ.
- **Retrospective risk** uses a ranked Test prefix. **Fixed-policy risk** applies a
  Validation threshold to Test and reports the resulting coverage. The two answer
  different questions; a nominal budget is not a guaranteed Test coverage.
- **Undefined risk** means no prediction was accepted. Means omit undefined risks;
  defined-risk counts identify which trials contributed. Reported risks are means
  across contributing trials, not pooled accepted-sample error rates. A zero-error trial has
  undefined error capture, although its risk at positive coverage is zero.

The report directories contain generated Markdown, JSON, and PNG supporting the
study. Their numerical records are retained unchanged during editorial revision.
Compact JSON supports aggregation checks, but sample-level metric replay requires
the raw NPZ files described in the reproducibility guide. A clean checkout does not
contain those ignored raw runs.
