# SameVerdict in Lean

[Scheduling](../docs/theory.md) · [Query order](../docs/query-order.md) · [Design](../docs/design.md) · [Finite bounds](../docs/finite-rounds.md) · [Rates](../docs/rounds.md)

Lean checks the path from a terminal decision to legal batches, the
finite-population test and the analysis of shuffled panels. It includes
an executable [dispatcher](SameVerdict/Dispatch.lean) and a worked
[deadline calculation](SameVerdict/Example.lean). The Python package
is a separate implementation.

## Find a theorem

[SameVerdict.lean](SameVerdict.lean) exports the public statements.
Names below are relative to `SameVerdict`.

| Question                                        | Start here                                                                                                                  |
| ----------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------- |
| Which batch can I afford?                       | [`Audit.deadline_iff`](SameVerdict/Deadline.lean) and [`Audit.required_le_iff`](SameVerdict/Price.lean)                     |
| How many rounds must I reserve?                 | [`Decision.unit_deadline_iff` and `Decision.remaining_iff`](SameVerdict/Frontier.lean)                                      |
| Can a buyer choose different IDs?               | [`Order.zero_iff`](SameVerdict/Rigidity.lean) and [`Decision.sample_minimax`](SameVerdict/Counting/Population.lean)         |
| Can another buyer improve the worst mean?       | [`Order.minimax`](SameVerdict/Rounds/Optimality.lean) and [`Cutoff.worstMean_bounds`](SameVerdict/Rounds/Mean.lean)         |
| How much can a biased order change?             | [`Reorder.worst` and `Reorder.reachable_sample`](SameVerdict/Counting/Reorder.lean)                                         |
| What does the sign test guarantee?              | [`Classification.audit_size` and `Classification.census`](SameVerdict/Sign/Classification.lean)                             |
| Can a test meet the target power by a deadline? | [`Cutoff.timely_design_iff`](SameVerdict/Sign/Timely.lean) for binary alternatives                                          |
| What can a log of serial stops guarantee?       | [`Decision.hard_at_stop`](SameVerdict/Frontier.lean) and [`Cutoff.fast_at_stop`](SameVerdict/Rounds/Paths.lean)             |
| Can extra spending overcome limited capacity?   | [`Cutoff.capacity_iff` and `Level.shorten_valid`](SameVerdict/Sign/Capacity.lean)                                           |
| Which tally takes longest?                      | [`Cutoff.binary_score`](SameVerdict/Rounds/Binary.lean) and [`Cutoff.majority_score_iff`](SameVerdict/Rounds/Majority.lean) |
| What changes with the margin?                   | [`Level.rate_floor`, `Level.center_gap` and `Level.sign_minimax`](SameVerdict/Rounds/Sign.lean)                             |

## Follow a proof

### From a verdict to a schedule

- [Decision](SameVerdict/Decision.lean) models a symmetric verdict on
  all words of a fixed length. `Decision.pivotal_path` constructs a
  tight continuation from any open prefix. [Frontier](SameVerdict/Frontier.lean)
  uses one such word to make every checkpoint tight at once.
  [Feedback](SameVerdict/Feedback.lean) characterizes the summaries
  that preserve the entire greedy schedule.
- [Order](SameVerdict/Order.lean) relates public ID assignments to query
  streams by a bijection. [Placement](SameVerdict/Placement.lean)
  transfers certificates between orders. [Commitment](SameVerdict/Commitment.lean)
  prices a prescribed first batch.
- [Panel](SameVerdict/Panel.lean) specializes the verdict to wins, ties
  and losses. [`Cutoff.trace_eq_greedy`](SameVerdict/Dispatch.lean)
  connects the two-gap computation to the abstract policy.
  `Cutoff.rounds_eq` identifies the computed count with
  [`Decision.rounds`](SameVerdict/Schedule.lean). `Cutoff.trace_bill`
  and `Cutoff.trace_verdict` give the spending and verdict guarantees.
  `Cutoff.given_decision` identifies the shifted table with the exact
  remaining decision. `Cutoff.given_minimum` recovers its minimum.
- [Paths](SameVerdict/Rounds/Paths.lean) characterizes the possible
  sequences of earliest decisions. `Cutoff.panel_of_path` realizes each
  without ties. The fastest witness preserves both the serial stop and
  the verdict. Assigning each stop’s probability to its fastest or slowest
  witness gives [sharp bounds from serial logs](../docs/theory.md#what-if-we-already-have-a-log-of-serial-stops).

### From a population to an approval

- [`Urn.pair_drift`](SameVerdict/Sign/Urn.lean) locates the worst urn
  in [`Level.margin_iff`](SameVerdict/Sign/Test.lean).
  [`Level.calibrated_cutoff`](SameVerdict/Sign/Calibration.lean)
  checks the recurrence. [`Example.interior_peak`](SameVerdict/Example.lean)
  shows why the largest urn can give the wrong answer.
- [`Cutoff.audit_count`](SameVerdict/Sign/Sampling.lean) counts approving
  subsets for any monotone table. [Power](SameVerdict/Sign/Power.lean)
  reduces size and power to two boundaries. `Level.design_optimal`
  prices hard deadlines under conditional control.
- [Unconditional](SameVerdict/Sign/Unconditional.lean) bounds power by a
  single cell and proves `Cutoff.binary_design_iff`. [Timely](SameVerdict/Sign/Timely.lean)
  replaces power by approval within a deadline. The size bound counts
  subsets, while timely power counts ordered draws. Both design criteria
  allow ties under the null.
- [Capacity](SameVerdict/Sign/Capacity.lean) turns the two extreme
  completions into ordinary tests on a shorter panel. `Cutoff.pending_iff`
  identifies open prefixes. `Cutoff.byRound_bounds` bounds timely approval
  using fixed checkpoints, the fastest path and physical capacity.
  Python supplies the numerical panel minima.

### From shuffled IDs to rounds

- [`Panel.draws_eq`](SameVerdict/Counting/Draw.lean) counts ordered
  samples of distinct IDs. [`Words.dispatch_sum`](SameVerdict/Counting/Blocks.lean)
  groups equivalent batches. For general symmetric decisions,
  [`Decision.miss_of_sublist`](SameVerdict/Rounds/Insertion.lean)
  reduces the analysis to [maximal open prefixes](SameVerdict/Rounds/OpenPrefix.lean).
- [`Cutoff.lateCount_law`](SameVerdict/Rounds/Binary.lean) connects
  binary word counts to ID permutations. For odd majorities,
  [`Panel.unread_tail`](SameVerdict/Rounds/Envelope.lean) controls the
  first rounds. [`Words.central_suffix`](SameVerdict/Counting/Suffix.lean)
  transfers a fair-bit estimate to a central tally.
  [`Panel.hasSuffix`](SameVerdict/Rounds/Dyadic.lean) covers every panel
  size. [`Cutoff.majority_bounds`](SameVerdict/Rounds/Majority.lean)
  assumes a [`Words.MajorityTable`](SameVerdict/Rounds/Certificates.lean).
  Lean proves the [recurrence](SameVerdict/Rounds/Suffix.lean).
  [Python](../benchmarks/tails.py) checks the numerical inequalities
  and the counterexample to a smaller correction.
- [Hoeffding](SameVerdict/Rounds/Hoeffding.lean) and
  [Exchange](SameVerdict/Rounds/Exchange.lean) give a finite-sum
  concentration bound. [Shuffle](SameVerdict/Rounds/Shuffle.lean)
  applies it at the last open prefix. [`Level.local_bound`](SameVerdict/Sign/Regularity.lean)
  controls ties uniformly over the margin. [Mean](SameVerdict/Rounds/Mean.lean)
  bounds the worst mean around a logarithmic center. [Optimality](SameVerdict/Rounds/Optimality.lean)
  extends the comparison to any nondecreasing round cost for each verdict.
  [`Example.all_ties`](SameVerdict/Example.lean) shows why regularity matters.

## Build and check

Install [Elan](https://lean-lang.org/install/) and run these commands
from `formal/` using the pinned [toolchain](lean-toolchain) and
[dependencies](lake-manifest.json).

```sh
lake build
lake lint
lake shake --keep-public --keep-prefix
```

For a focused build, pass the module name to `lake build`. See
[lakefile.toml](lakefile.toml) for linter settings and the
[Lean workflow](../.github/workflows/lean.yml) for sandboxed proof replay.
