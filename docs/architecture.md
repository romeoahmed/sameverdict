# Architecture

The CLI loads training dependencies for fitting and Matplotlib for reports.
Ranking and repair audits replay saved decisions using NumPy and SciPy.
A budget audit also refits the two comparison classifiers.

| Module                                            | Responsibility                                                                |
| ------------------------------------------------- | ----------------------------------------------------------------------------- |
| `protocol.py`                                     | Dataset/model names, frozen grids, candidate order, audit budgets             |
| `data.py`                                         | Source verification, feature deduplication, stratified split identities       |
| `fitting.py`                                      | Classifier pipelines and Train-fitted PCA geometry                            |
| `scores.py`                                       | Probability/local scores, Reference temperature fit, neighbor queries         |
| `metrics.py`                                      | Exact-tie prefix risks, AUGRC, fixed-threshold acceptance                     |
| `repair.py`                                       | Exact-count replacements, Validation choice, explicit sampled-label decisions |
| `experiment.py`, `repair_study.py`                | Compose fitting and scoring; persist trial evidence                           |
| `artifacts.py`                                    | Strict JSON, provenance, complete trial products, partition checks            |
| `evidence.py`, `repair_evidence.py`               | Protocol validation and numerical replay                                      |
| `report.py`, `diagnostics.py`, `repair_report.py` | Aggregate audited records and render PNG figures                              |
| `cli.py`                                          | Parse commands and run the explicit dataset/model/seed product                |

Frozen, slotted dataclasses group related arrays. The arrays remain mutable,
so operations that change an acceptance set copy its mask first. Fitting uses
scoped thread limits. Reports render PNGs with Matplotlib Figure/Agg.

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

## Label-budget extension

`budget_cache.py` fits the original classifier once per split and builds the
selection input from purchased history, purchased Validation and unlabeled
Deployment rows. `budget.py` selects a ranking and freezes both sides of each
exchange. Its audit can obtain labels only through the pair-query callback in
`budget_study.py`.

After the decision, `budget_evidence.py` replays purchases and independently
enumerates the paired null tail at each look. `budget_comparison.py` checks
the split against the source dataset, refits the two comparators and counts
each model's errors. `budget_replay.py` renders the recorded purchases and
decision as local HTML. [Budget protocol](budget-protocol.md)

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

See [audit scope](reproducibility.md#audit-scope) for the checks that can be
made from saved scores, labels, and sampling orders.
