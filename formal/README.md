# SameVerdict proofs

[Derivation](../docs/theory.md) · [Worked examples](SameVerdict/Example.lean) · [Library root](SameVerdict.lean)

Lean verifies the mathematical guarantees and a dispatcher for wins,
ties and losses. The [worked sign test](SameVerdict/Example.lean)
derives the allowance needed for six rounds and recalculates it for
three remaining rounds. Python evaluates the [numerical benchmark](../docs/protocol.md).
Its sampling, scheduling, billing and replay code are tested separately.

## Build and check

Install [Elan](https://lean-lang.org/install/) and run from this directory.

```sh
lake build
lake lint
lake shake --keep-public --keep-prefix
```

To check one module, use a target such as `lake build SameVerdict.Frontier`.
The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin
Lean and its dependencies. Decision, scheduling and placement proofs
use only Lean's standard libraries.

[Package options](lakefile.toml) enable Lean's extra linters and treat
warnings as errors. Modules importing Mathlib also use its
[standard linter set](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/Init.lean#L86-L124)
except for the file header convention. These checks run during compilation.
`No environment linters were run` refers to Lake's separate checks on
compiled declarations.

[Linux CI](../.github/workflows/lean.yml) runs `lake check --paranoid`
for sandboxed kernel replay. The allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Read by claim

Names are relative to `SameVerdict`. The proofs use zero-based IDs.
A prefix of length `s` contains the IDs `i` with `i.val < s`.

### Prefix decisions

- [Deadline](SameVerdict/Deadline.lean) proves `Audit.deadline_iff`. A
  missed deadline has a chain of blocked jumps. [Price](SameVerdict/Price.lean)
  gives the least allowance in `Audit.required_le_iff` and the success
  mass in `Audit.quantile`.
- [Feedback](SameVerdict/Feedback.lean) characterizes summaries that
  preserve every greedy order in `Audit.Signal.same_trace_iff`.

### Symmetric decisions on all words

- [Decision](SameVerdict/Decision.lean) constructs `Decision.of` for a
  permutation-invariant verdict. At any open prefix, `pivotal_path`
  realizes every attainable stop by changing a single answer in the
  same word. `tight_completion` makes every later checkpoint tight.
  `attainable_iff` gives the interval of possible stops.
- [Schedule](SameVerdict/Schedule.lean) proves the endpoint formula and
  the adjacent capacity exchange `Decision.swap_widths`.
  [Frontier](SameVerdict/Frontier.lean) compares fixed and adaptive
  deadlines, including the unit-price tests `Schedule.calendar_iff` and
  `Decision.remaining_iff`. [`Decision.extraFor_attained`](SameVerdict/Price.lean)
  gives one input attaining the worst-case allowance for every deadline.

### Buyers who choose IDs

- [Order](SameVerdict/Order.lean) proves `Order.bijective` and
  `Order.forced_iff` for public assignments and query streams.
  [Placement](SameVerdict/Placement.lean) supplies `Word.transfer` for
  comparing deadlines and `Decision.earliest_of_subset` for reordering
  a certificate.
- [Rigidity](SameVerdict/Rigidity.lean) proves `Order.force_prefix`,
  the local zero-allowance rule `zero_iff` and the same-assignment
  round comparison `covers_ids` at unlimited capacity.
- [Commitment](SameVerdict/Commitment.lean)
  gives `Decision.first_block_iff` for monotone costs and caps.
  `first_bill_iff` gives the minimum allowance for any price order.
  `first_endpoint_iff` recovers the prefix endpoint even when later
  batches can contain any fresh IDs.
- [Population](SameVerdict/Counting/Population.lean) proves
  `Decision.sample_minimax` for any alphabet and nondecreasing prices. [Optimality](SameVerdict/Rounds/Optimality.lean)
  uses full support in `Order.legal_of_mean` to turn equality of mean
  bills into a budget guarantee in query order.

### Wins, ties and losses

- [Cutoff](SameVerdict/Cutoff.lean) and [Panel](SameVerdict/Panel.lean)
  derive the two gaps and `Cutoff.minimax_exit`.
  [Dispatch](SameVerdict/Dispatch.lean) proves `Cutoff.trace_eq_greedy`,
  `trace_bill` and `trace_verdict` for the executable Lean rule.
- [Test](SameVerdict/Sign/Test.lean) and [Calibration](SameVerdict/Sign/Calibration.lean)
  give `Level.valid_iff` and `Level.calibrated_cutoff`.
  [Sampling](SameVerdict/Sign/Sampling.lean) and [Classification](SameVerdict/Sign/Classification.lean)
  connect the sample to `Classification.audit_size` and `census`.
- [Words](SameVerdict/Counting/Words.lean) counts full populations.
  [Benchmark](SameVerdict/Counting/Benchmark.lean) relates the block
  recurrence `Words.dispatch_sum` to shuffled IDs in `Cutoff.draw_deadline`.
- [Static](SameVerdict/Counting/Static.lean) gives `Cutoff.fixed_mean`.
  [Tails](SameVerdict/Rounds/Tails.lean) and [Sign](SameVerdict/Rounds/Sign.lean)
  bound adaptive rounds under the [regularity assumptions](../docs/rounds.md).
  `Example.all_ties` shows what can fail without regularity.
