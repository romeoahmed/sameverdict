# Architecture

Small array functions implement the scientific rules. Fitting, randomness, files,
and figures have explicit boundaries. The two protocols share infrastructure
without sharing their incompatible statistical claims.

## Dependency direction

The following map shows the main imports; arrows point from a consumer to the
modules it uses. Shared helpers are listed once rather than on every branch.

```text
cli ──> experiment / repair_study ──> fitting / data / scores / repair
    ├─> evidence ──> repair_evidence ──> repair
    └─> report ──> evidence / diagnostics / repair_report

scientific rules ──> protocol
persistence and replay ──> artifacts
ranking evaluation ──> metrics
```

| Module                                            | Responsibility                                                                |
| ------------------------------------------------- | ----------------------------------------------------------------------------- |
| `protocol.py`                                     | Dataset/model names, frozen grids, candidate order, audit budgets             |
| `data.py`                                         | Source verification, feature deduplication, stratified split identities       |
| `fitting.py`                                      | Train-only predictor and PCA pipelines, shared by both studies                |
| `scores.py`                                       | Probability/local scores, Reference temperature fit, neighbor queries         |
| `metrics.py`                                      | Exact-tie prefix risks, AUGRC, fixed-threshold acceptance                     |
| `repair.py`                                       | Exact-count replacements, Validation choice, explicit sampled-label decisions |
| `experiment.py`, `repair_study.py`                | Compose fitting and scoring; persist trial evidence                           |
| `artifacts.py`                                    | Strict JSON, provenance, complete trial products, partition checks            |
| `evidence.py`, `repair_evidence.py`               | Protocol validation and numerical replay                                      |
| `report.py`, `diagnostics.py`, `repair_report.py` | Aggregate audited records and render PNG figures                              |
| `cli.py`                                          | Parse commands and run the explicit dataset/model/seed product                |

The audit path imports neither scikit-learn fitting nor Matplotlib. The CLI loads
those dependencies only for commands that need them. No compatibility aliases,
custom estimators, registries, or configuration framework are maintained.

## Ownership and effects

`Dataset`, `Split`, `Neighborhood`, `Selection`, `Curve`, and `Replacement` are
frozen, slotted value groups. Their NumPy arrays are not deeply immutable.
Functions leave caller-owned arrays unchanged; local temporary updates avoid
unnecessary copies. Do not infer array equality or deep freezing from a dataclass.

scikit-learn fitting occurs on Train, except the explicitly Reference-trained
error predictor and temperature fit. After fitting, estimators supply fixed
prediction functions. Randomness uses explicit seeds or supplied permutations;
native thread limits are scoped to a trial. JSON rejects nonfinite values and
duplicate keys, and writes never overwrite evidence. Numerical archives disable
pickle. Matplotlib uses explicit Figure/Agg objects.

## Statistical flow

Train fits the classifier and standardized, unwhitened 95%-variance PCA geometry.
Reference supplies error residuals, class support, and temperature. Validation
chooses parameters. In the ranking study, it also chooses coverage thresholds;
Test only evaluates the resulting policies and selected score arrays.

The repair study instead freezes a baseline, challenger, and cap on Validation.
It computes only their scores on an initially unlabeled Deployment batch. Matching
preserves both acceptance sets. Supplied pair permutations determine acquisition;
certificate functions receive only queried prefixes. The simulator retains hidden
labels for evaluation, but they cannot affect a stopping decision. Every algorithm
pays for both endpoints up to its first passing look, or the last scheduled look
if it never certifies.

## Computation and replay

Rank curves sort once in $O(n\log n)$, then average exact ties in $O(n)$ storage
and work. Local selection reuses neighbor queries and per-$k$ Validation means;
unselected Test scores are not computed. Repair selection sorts each proposal
and reuses each replacement ordering across caps. LoRe processes 256 queries
per distance block to bound temporary storage.

The paired certificate evaluates one symmetric hypergeometric tail. The
[endpoint proof](repair-theory.md#one-tail-evaluation-of-the-supremum) removes an
$O(r-m+1)$ nuisance-total array and that many tail evaluations; it does not claim
that SciPy's tail routine itself has constant cost. Local audit memoization reuses
identical observed count tables and never supplies additional labels.

Audits validate complete trial identities, frozen protocol metadata, partitions,
and saved decisions. Ranking replay cannot recover unselected candidate scores;
it checks the recorded candidate grid/minimum and reconstructs selected metrics.
Repair replay also regenerates tie orders, pair orders, and Validation choices.
Neither audit refits the classifier or establishes that a claimed error vector
came from it. Full numerical reproduction and boundary review remain separate
checks, documented in [reproducibility](reproducibility.md).
