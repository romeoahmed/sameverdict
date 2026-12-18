# SameVerdict in Lean

[Scheduling](../docs/theory.md) · [Query order](../docs/query-order.md) · [Design](../docs/design.md) · [Finite bounds](../docs/finite-rounds.md) · [Rates](../docs/rounds.md)

Lean checks the path from a terminal decision to legal batches, the
finite-population test and the analysis of shuffled panels. It includes
an executable [dispatcher](SameVerdict/Dispatch.lean) and a worked
[deadline calculation](SameVerdict/Example.lean). The Python package
is a separate implementation.

## Read the statements first

The [library root](SameVerdict.lean) exports the public statements.
The [module system](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/)
keeps proof details local. Names below are relative to `SameVerdict`.
Run this from `formal/` after [building](#build-and-check).

```sh
printf '%s\n' 'import SameVerdict' \
  '#check SameVerdict.Cutoff.majority_bounds' \
  '#print axioms SameVerdict.Cutoff.majority_bounds' | lake env lean --stdin
```

[`#check`](https://lean-lang.org/doc/reference/latest/find/?domain=Verso.Genre.Manual.section&name=hash-check)
shows the declaration with its hypotheses. [`#print axioms`](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
reports transitive axiom dependencies. An ordinary hypothesis does
not appear in that list. In particular, `Cutoff.majority_bounds` takes
a [`Words.MajorityTable`](SameVerdict/Rounds/Certificates.lean) as an
argument. Inspect the fields with `#print SameVerdict.Words.MajorityTable`.

| Question                                        | Start here                                                                                                                  |
| ----------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------- |
| Which batch can I afford?                       | [`Audit.deadline_iff`](SameVerdict/Deadline.lean) and [`Audit.required_le_iff`](SameVerdict/Price.lean)                     |
| How many rounds must I reserve?                 | [`Decision.unit_deadline_iff` and `Decision.remaining_iff`](SameVerdict/Frontier.lean)                                      |
| Can a buyer choose different IDs?               | [`Order.zero_iff`](SameVerdict/Rigidity.lean) and [`Decision.sample_minimax`](SameVerdict/Counting/Population.lean)         |
| Can another buyer improve the worst mean?       | [`Order.minimax`](SameVerdict/Rounds/Optimality.lean) and [`Cutoff.worstMean_bounds`](SameVerdict/Rounds/Mean.lean)         |
| How much can a biased order change?             | [`Reorder.worst` and `Reorder.reachable_sample`](SameVerdict/Counting/Reorder.lean)                                         |
| What does the sign test guarantee?              | [`Classification.audit_size` and `Classification.census`](SameVerdict/Sign/Classification.lean)                             |
| Can a test meet the target power by a deadline? | [`Cutoff.timely_design_iff`](SameVerdict/Sign/Timely.lean) for binary alternatives                                          |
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
  prices a prescribed first batch. IDs start at zero.
- [Panel](SameVerdict/Panel.lean) specializes the verdict to wins, ties
  and losses. [`Cutoff.trace_eq_greedy`](SameVerdict/Dispatch.lean)
  connects the two-gap computation to the abstract policy.
  `Cutoff.rounds_eq` identifies the computed count with
  [`Decision.rounds`](SameVerdict/Schedule.lean). `Cutoff.trace_bill`
  and `Cutoff.trace_verdict` give the spending and verdict guarantees.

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
  combines these steps. Lean proves the [recurrence](SameVerdict/Rounds/Suffix.lean).
  [Python](../benchmarks/tails.py) checks the 27 pairs of numerical
  inequalities and the counterexample to a smaller correction.
- [Hoeffding](SameVerdict/Rounds/Hoeffding.lean) and
  [Exchange](SameVerdict/Rounds/Exchange.lean) give a finite-sum
  concentration bound. [Shuffle](SameVerdict/Rounds/Shuffle.lean)
  applies it at the last open prefix. [`Level.local_bound`](SameVerdict/Sign/Regularity.lean)
  controls ties uniformly over the margin. [Mean](SameVerdict/Rounds/Mean.lean)
  bounds the worst mean around a logarithmic center. [Optimality](SameVerdict/Rounds/Optimality.lean)
  extends the comparison to any nondecreasing round cost for each verdict.
  [`Example.all_ties`](SameVerdict/Example.lean) shows why regularity matters.

## Build and check

Install [Elan](https://lean-lang.org/install/). The [toolchain](lean-toolchain)
and [manifest](lake-manifest.json) pin Lean and the libraries.

```sh
lake build
lake lint
lake shake --keep-public --keep-prefix
```

Use `lake build SameVerdict.Sign.Timely` to build a single module.
[This project](lakefile.toml) treats warnings as errors and enables Lean's extra
linters. Modules that import Mathlib also use its standard linters
except for the file header check.

[Linux CI](../.github/workflows/lean.yml) runs [`lake check`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
in a sandbox with only `propext`, `Classical.choice` and `Quot.sound`
allowed as axioms. Pushes to `main` and manual runs add `--paranoid`
to replay proofs with all bundled external checkers.
