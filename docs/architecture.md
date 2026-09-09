# Architecture

The project uses a functional core with explicit fitting and I/O boundaries. Ordinary
arrays flow through small transformations; no custom estimator framework, registry, or
dependency injection layer is needed.

## Module responsibilities

| Module                        | Owns                                                                   |
| ----------------------------- | ---------------------------------------------------------------------- |
| `data.py`                     | Fixed datasets, downloads, deduplication, stratified sample identities |
| `protocol.py`                 | Frozen models, candidate order, complete selector set                  |
| `scores.py`                   | Probability scores, residuals, local statistics, explicit fitting      |
| `metrics.py`                  | Tie-aware ranking, generalized risk, fixed-threshold decisions         |
| `experiment.py`               | Train/Reference fitting, Validation selection, trial persistence       |
| `evidence.py`                 | Required protocol evidence and numerical replay                        |
| `report.py`, `diagnostics.py` | Derived tables and Matplotlib PNG figures                              |
| `cli.py`                      | Small argparse interface                                               |

`Dataset`, `Split`, `Neighborhood`, `Selection`, and `Curve` are frozen, slotted
records. Arrays inside them remain mutable Python objects. Functions do not modify
caller-owned arrays; temporary local arrays may be updated when that is clearer and
avoids unnecessary copies. This is an ownership convention, not deep freezing.

## Data and statistical flow

```text
Train -> predictor and PCA geometry
Reference -> errors, residuals, Trust class support, temperature
Validation -> candidate AURCs -> selected parameters -> coverage thresholds
Test -> scores for selected parameters -> final metrics
```

Both fitted pipelines see Train only. Reference is disjoint from classifier training.
Validation selects parameters and deployment thresholds. Test labels are used for final
evaluation; they never enter candidate choice.

`choose_local` computes each Validation neighborhood statistic once per $k$, visits
candidates in deterministic simplicity order, then scores Test only for the winner. All
candidate Validation AURCs are retained, but unsuccessful Test candidates are neither
calculated nor stored. The full Reference neighbor query is reused by the extension. A
changed Test query batch cannot change Validation selection.

scikit-learn's stateful estimators remain at the explicit fitting boundary. After
fitting, they are treated as fixed prediction functions. Every selector shares the same
classifier. Feature-based neighborhood methods share the training-fitted geometry; the
confidence-only control uses uncertainty as its one-dimensional coordinate.
Probability-only selectors use no geometry. Numerical thread limits are scoped to a
trial.

## Metrics and cost

Scores are sorted once. Adjacent score changes identify exact tie blocks; their error
fractions give expected prefix errors under random within-block ordering. The curve
needs $O(n\log n)$ sorting and $O(n)$ further work and storage. It does not perform a
second unique-value sort. Near-ties remain distinct.

Reference storage is $O(md)$ for $m$ examples in $d$ dimensions. Neighbor lookup uses
scikit-learn; brute-force distance work is $O(md)$ per query before neighbor selection,
with different tree behavior in suitable low-dimensional cases. Local means cost $O(k)$
per query. Reusing statistics avoids repeating this work for each strength. Correction
and blending use 15 Validation rankings; local error uses three. Only the selected
configuration produces a Test score for each local method. There is no asymptotic or
measured end-to-end speedup claim beyond these removed computations.

## Evidence boundary

The audit requires the manifest's full Cartesian product, the protocol's entire selector
set and candidate grids, both policy budgets, valid split identities, and binary errors.
It then reconstructs ranking metrics and threshold outcomes. It cannot reconstruct
unselected candidate scores because those arrays were never persisted; their recorded
AURCs and chosen minimum are checked instead.

Reports read audited NPZ files with pickle loading disabled, then write to a fresh
directory. Each trial archive is opened once when drawing the risk curves. Fresh report
destinations prevent stale extension figures from surviving a base report. The original
compact evidence remains historical provenance; source hashes belong to the run that
produced them. See [reproducibility](reproducibility.md).
