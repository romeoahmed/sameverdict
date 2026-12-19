# Reviewing the Lean proofs

[Public imports](SameVerdict.lean) · [Mathematics](../docs/scheduling.md) · [Statistical design](../docs/power.md) · [Exact counts](../docs/benchmarks.md)

Start with the guarantee you want to check. The names below are relative
to `SameVerdict`. Lean proves properties of the [dispatcher](SameVerdict/Dispatch.lean)
and its mathematical model. The [Python benchmarks](../docs/benchmarks.md)
evaluate particular designs. The Python implementation and the
[retrospective study](../docs/experiments.md) are outside the proofs.

## Decisions and purchases

An `Audit` records what the buyer knows and what it can spend. A
`Decision` specializes it to a symmetric verdict on an ordered word.
A `Cutoff` uses wins, ties and losses. Follow the same request from
[its remaining quotas](SameVerdict/Panel.lean) to the actual trace.

| Question                                                | Entry points                                                                                                        |
| ------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------- |
| Does the dispatcher preserve the bill and verdict?      | [`Cutoff.trace_eq_greedy`, `Cutoff.trace_bill` and `Cutoff.trace_verdict`](SameVerdict/Dispatch.lean)               |
| Which batch can I afford?                               | [`Audit.deadline_iff`](SameVerdict/Deadline.lean) and [`Audit.required_le_iff`](SameVerdict/Price.lean)             |
| Which feedback is enough to reproduce the batches?      | [`Audit.Signal.same_trace_iff`](SameVerdict/Feedback.lean)                                                          |
| Which input makes the worst case tight?                 | [`Decision.pivotal_path` and `Decision.tight_word`](SameVerdict/Decision.lean)                                      |
| How many rounds must I reserve?                         | [`Decision.unit_deadline_iff` and `Decision.remaining_iff`](SameVerdict/Frontier.lean)                              |
| How much does a prescribed first batch cost?            | [`Decision.first_bill_iff`](SameVerdict/Commitment.lean)                                                            |
| Can a buyer choose different IDs?                       | [`Order.zero_iff`](SameVerdict/Rigidity.lean) and [`Decision.sample_minimax`](SameVerdict/Counting/Population.lean) |
| When does one review finish first under every schedule? | [`Decision.rounds_le_all_iff` and `Decision.probes_iff`](SameVerdict/Rounds/Timing.lean)                            |
| How early can I certify a saving?                       | [`Decision.saving_prefix` and `Decision.strict_saving_iff`](SameVerdict/Rounds/Saving.lean)                         |

## Serial logs and capacity

[Serial logs](../docs/serial-logs.md) constrain which histories are possible.
[Capacity calendars](../docs/capacity.md) must cover every possible input.
Lean indexes rounds from zero when looking up capacity.

| Question                                                                 | Entry points                                                                                                                           |
| ------------------------------------------------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------- |
| What can a serial log guarantee?                                         | [`Cutoff.rounds_at_stop_iff` and `Cutoff.reorder_at_stop_iff`](SameVerdict/Rounds/Serial.lean)                                         |
| What is the range at unit prices, zero allowance and unlimited capacity? | [`Cutoff.unit_rounds_at_stop_iff`](SameVerdict/Rounds/Quotas.lean)                                                                     |
| Can several schedules all be late on the same input?                     | [`Cutoff.delay_iff` and `Cutoff.universal_slowest_iff`](SameVerdict/Rounds/Serial.lean)                                                |
| Can reordering answers skip a round count?                               | [`Decision.rounds_at_histogram`](SameVerdict/Rounds/Interpolation.lean) and [`Cutoff.rounds_at_entry`](SameVerdict/Rounds/Serial.lean) |
| Which distributions fit a serial log?                                    | [`Cutoff.histogram_iff` and `Cutoff.law_iff`](SameVerdict/Counting/Replay.lean)                                                        |
| How close can a proposed law get?                                        | [`Allocation.optimal`](SameVerdict/Counting/Allocation.lean) and [`tight_intervals_optimal`](SameVerdict/Counting/Intervals.lean)      |
| Can a log recover rounds and purchases?                                  | [`Cutoff.replay_count` and `Words.draws_eq_iff_totals`](SameVerdict/Counting/Replay.lean)                                              |
| How many slots preserve every completion time?                           | [`Cutoff.no_delay_iff` and `Decision.no_delay_iff`](SameVerdict/Rounds/Calendar.lean)                                                  |
| What if only one deadline matters?                                       | [`Cutoff.by_deadline_iff` and `Decision.zero_deadline_iff`](SameVerdict/Rounds/Calendar.lean)                                          |
| Which slots protect several deadlines?                                   | [`Cutoff.reserved_eq` and `Cutoff.reservation_le_iff`](SameVerdict/Rounds/Calendar.lean)                                               |
| How much does a capacity calendar cost?                                  | [`Decision.calendar_price_iff`](SameVerdict/Rounds/Calendar.lean)                                                                      |

## Sign tests and power

A uniform subset suffices for [test size and power](../docs/sign-test.md).
The [timely approval calculation](../docs/power.md#which-budget-buys-timely-approval)
uses the ordered sample. Its common-threshold criterion assumes binary
alternatives.

| Question                                        | Entry points                                                                                                                |
| ----------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------- |
| What does the sign test guarantee?              | [`Classification.audit_size` and `Classification.census`](SameVerdict/Sign/Classification.lean)                             |
| How is the table calibrated?                    | [`Level.valid_iff`](SameVerdict/Sign/Test.lean) and [`Level.calibrated_cutoff`](SameVerdict/Sign/Calibration.lean)          |
| Which populations decide size and power?        | [`Cutoff.size_iff` and `Cutoff.power_iff`](SameVerdict/Sign/Power.lean)                                                     |
| Which panels meet the design targets?           | [`Level.design_optimal`](SameVerdict/Sign/Power.lean) and [`Cutoff.binary_design_iff`](SameVerdict/Sign/Unconditional.lean) |
| When can an all-win sample pass?                | [`Level.sweep_iff` and `Cutoff.overall_sweep_iff`](SameVerdict/Sign/Panels.lean)                                            |
| Why can one sampled tie change the optimum?     | [`Cutoff.lead_choices`, `Cutoff.lead_counts` and `Cutoff.lead_ceiling`](SameVerdict/Sign/Unconditional.lean)                |
| How do the counts update from row to row?       | [`Cutoff.panelCount_eq`](SameVerdict/Sign/Counts.lean)                                                                      |
| When must every valid test reject a cell?       | [`Level.conditional_reject_iff` and `Cutoff.overall_reject_iff`](SameVerdict/Sign/Panels.lean)                              |
| How do you prove a panel is optimal?            | [`Cutoff.power_ceiling`, `Cutoff.panel_saddle` and `Cutoff.panel_minimum`](SameVerdict/Sign/Panels.lean)                    |
| Can a test meet the target power by a deadline? | [`Cutoff.timely_design_iff`](SameVerdict/Sign/Timely.lean) for binary alternatives                                          |
| When does approval use the full capacity?       | [`Cutoff.byRound_eq_iff`, `Cutoff.capacity_curve` and `Cutoff.capacity_iff`](SameVerdict/Sign/Capacity.lean)                |

## Uniform shuffles

Fix a tally before shuffling. [Finite bounds](../docs/finite-rounds.md)
compare tallies. [Budget estimates](../docs/rates.md#pricing-a-deadline)
use the contraction of the remaining distance. The upper bounds need
regularity and the matching lower bounds use a critical tally.

| Question                                                 | Entry points                                                                                                                |
| -------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------- |
| Which tally takes longest?                               | [`Cutoff.binary_score`](SameVerdict/Rounds/Binary.lean) and [`Cutoff.majority_score_iff`](SameVerdict/Rounds/Majority.lean) |
| Why is seven the sharp deadline correction?              | [`Cutoff.majority_bounds` and `Cutoff.majority_offset_iff`](SameVerdict/Rounds/Majority.lean)                               |
| How much can a biased order change?                      | [`Reorder.worst` and `Reorder.reachable_sample`](SameVerdict/Counting/Reorder.lean)                                         |
| Can another buyer improve the worst mean?                | [`Order.minimax`](SameVerdict/Rounds/Optimality.lean) and [`Cutoff.worstMean_bounds`](SameVerdict/Rounds/Mean.lean)         |
| What deadline works under a uniform shuffle?             | [`Cutoff.deadline_tail` and `Cutoff.finish_by`](SameVerdict/Rounds/Tails.lean)                                              |
| Can we locate the finishing round at a critical tally?   | [`Cutoff.critical_window` and `Cutoff.two_rounds`](SameVerdict/Rounds/Tails.lean)                                           |
| How much extra budget does a deadline need?              | [`Cutoff.budget_bracket` and `Cutoff.budget_estimate`](SameVerdict/Rounds/Budget.lean)                                      |
| Can one order attain the hard deadline for every budget? | [`Cutoff.critical_hard`](SameVerdict/Rounds/Budget.lean)                                                                    |
| Why does shuffling alone give no speedup guarantee?      | [`Cutoff.StopPath.on_ties` and `Cutoff.tight_on_ties`](SameVerdict/Rounds/Paths.lean)                                       |
| What changes with the margin?                            | [`Level.rate_floor`, `Level.center_gap` and `Level.sign_minimax`](SameVerdict/Rounds/Sign.lean)                             |

## Which numbers are proved in Lean?

The [odd-majority theorem](SameVerdict/Rounds/Majority.lean) needs two
finite results. [`Words.majorityTable`](SameVerdict/Rounds/Table.lean)
proves [27 pairs of inequalities](../docs/finite-rounds.md#finite-checks)
used in the uniform upper bounds. `Words.central_miss` proves that a
512–511 tally misses round 16 too often for a correction of six.
Together these make seven the **smallest** uniform integer correction
for 99% coverage. The mean bound has no corresponding sharpness claim.

[Packed digits](SameVerdict/Counting/Packed.lean) encode many tallies
at once. A planner groups them. [`Words.Query.step`](SameVerdict/Rounds/Bands.lean)
justifies each rounding step and the kernel checks the resulting comparisons.

For [panel design](../docs/power.md), Lean proves the counting recurrence
and the criteria for excluding sizes and certifying optimal power.
[Python](../benchmarks/power.py) checks their numerical premises for 512
disagreements. Likewise [the budget theorem](SameVerdict/Rounds/Budget.lean)
gives the inequalities used in the [million-vote calculation](../benchmarks/tails.py).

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
