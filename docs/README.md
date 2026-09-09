# Documentation

Start with the [ranking paper](paper.md) for confidence ordering, or the
[repair overview](repair-results/README.md) for certification and label cost.
The table below locates each research stage. Protocols record experimental
choices; the research record preserves how those choices developed.

| Stage                        | Target and evidence                                                     | Design and argument                                                                                                                                                                |
| ---------------------------- | ----------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Original ranking             | Untouched Test; 100 fitted trials                                       | [Paper](paper.md), [protocol](protocol.md), [results](results/README.md)                                                                                                           |
| Locality/shrinkage extension | Untouched Test; 140 trials including the original 100 combinations      | [Protocol](extension-protocol.md), [results](extension-results/README.md), [diagnostics](extension-results/diagnostics.md)                                                         |
| Oracle illustration          | A deterministic squared-error identity; no fitted classifiers           | [Derivation](research-direction.md#4-oracle-approximation-and-finite-sample-shrinkage), [figure](projection-results/projection.png), [numbers](projection-results/projection.json) |
| Fixed-batch repair           | 210 development and 90 new-dataset fits; purchased labels on Deployment | [Results](repair-results/README.md), [protocol](repair-protocol.md), [theory](repair-theory.md)                                                                                    |

Read the [research record](research-direction.md) for hypotheses, adaptation
chronology, and negative findings. The [citation audit](references.md) identifies
which sources support each claim and which implementations are adaptations.
[Reproducibility](reproducibility.md) contains complete commands and evidence
limits; [architecture](architecture.md) and [development](development.md) explain
how to change the implementation.

## Terms and interpretation

**Coverage** is the fraction of predictions accepted. **Selective risk** is their
error rate. In the ranking study, Train, Reference, Validation, and Test name
disjoint partitions with different roles. In repair, Deployment replaces Test:
its labels are initially hidden and can be acquired by the audit.

A **replacement** exchanges equally many accepted and rejected items. Each
sampled pair costs two labels. A **replacement census** queries all exchanged
items, not every item in the batch. A certificate approves the entire proposed
set under the specified error budget; it is not a guarantee that each accepted
prediction is correct.

## Reading the numbers

- AURC averages conditional error over nonempty ranked prefixes. Exact score ties
  average uniform within-block orders. Lower is better.
- AUGRC integrates accepted-error mass, with interpolation specified in the paper.
  It is secondary and does not choose the ranking study's parameters.
- Retrospective Test prefixes differ from applying a Validation threshold to Test.
  A nominal threshold budget does not guarantee Test coverage.
- Repair keeps the accepted count exactly fixed and charges two labels per sampled
  replacement pair. A complete replacement census is reported separately.
- Paired differences share a fitted classifier. Split SD is descriptive;
  overlapping splits are not independent replications. Conditional Monte Carlo
  intervals concern audit randomization on fixed fitted batches only.
- Zero acceptance has undefined risk (`null`), and zero original errors have
  undefined error capture. Means omit undefined entries; fixed-policy risk tables
  report the number of defined trials.
  Risk means average trial-level rates rather than pool all accepted labels.
- Wins use unrounded differences with tolerance $10^{-12}$; rounded table entries
  can coincide even when their underlying values differ.

Result tables retain generated values and historical provenance; their surrounding
prose may be edited for clarity. Raw arrays are required for replay. See
[the audit scope](reproducibility.md#audit-scope) for what replay can verify.
