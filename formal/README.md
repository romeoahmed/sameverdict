# SameVerdict proofs

The proofs start with a verdict on a finite word and a price for each
purchase. The main question is how many answers a buyer can order before
seeing the next response. Start with the [derivation](../docs/theory.md)
or the [worked examples](SameVerdict/Example.lean).

- `Example.six_rounds` gives the exact price of a six-round guarantee
  for a sample of 64 from 512 disagreements at level 1/20.
- `Example.all_ties` gives a rule that can take linearly many rounds
  under a uniform shuffle, despite balanced initial quotas.

## Build and check

Install [Elan](https://lean-lang.org/install/). From this directory, build
the module you are editing. For example, both of these targets use only
Lean's standard libraries.

```sh
lake build SameVerdict.Frontier SameVerdict.Placement
```

Use `lake build` for the whole library. [Lean 4.37.1](lean-toolchain)
builds the [locked dependencies](lake-manifest.json), including
[Mathlib source v4.37.0](https://github.com/leanprover-community/mathlib4/tree/v4.37.0).
Mathlib's [binary cache](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Cache/Requests.lean#L984-L1003)
requires an exact toolchain match. CI compiles the imported dependencies
on a cold run and caches `.lake/packages` by platform, toolchain and
manifest. A failed project proof can still leave a usable dependency cache.
Each run builds SameVerdict from source.

In [Linux CI](../.github/workflows/lean.yml), `lean-action` builds and
lints the library. CI checks imports with `lake shake --keep-public --keep-prefix`
and replays the proofs with [`lake check --paranoid`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).
The latter checks the exported environment with Lean's kernel and all
five bundled external checkers. It uses `bubblewrap` and permits only
`propext`, `Classical.choice` and `Quot.sound`.

## Read by claim

All names are in the `SameVerdict` namespace. The first two groups
require no cutoff table.

### Prefix decisions

- [Deadline](SameVerdict/Deadline.lean) proves `Audit.deadline_iff`.
  A missed deadline has a chain of blocked jumps.
  [Price](SameVerdict/Price.lean) turns the chain into the exact allowance
  in `Audit.required_le_iff` and the best success mass in `Audit.quantile`.
- [Feedback](SameVerdict/Feedback.lean) characterizes the summaries that
  preserve every order in `Audit.Signal.same_trace_iff`.

### Symmetric decisions on all words

- [Decision](SameVerdict/Decision.lean) constructs `Decision.of` for any
  permutation-invariant verdict. `staircase` bounds how fast the earliest
  stop moves, `tight_word` gives a common worst word and `minimum_after`
  reduces a partially read panel to its suffix.
- [Schedule](SameVerdict/Schedule.lean) proves the endpoint formula and
  the adjacent capacity exchange in `Decision.swap_widths`.
  [Frontier](SameVerdict/Frontier.lean) proves `Decision.fixed_iff`,
  `Decision.deadline_iff` and the unit-price test `Schedule.calendar_iff`.
  [`Decision.extraFor_eq`](SameVerdict/Price.lean) identifies the hard
  price with the supremum of path prices.
- [Placement](SameVerdict/Placement.lean) constructs the public-order
  witness in `Word.transfer`. The zero-allowance argument uses
  `Decision.pivotal_at_earliest`, `id_bound` and `within_stop`.
  `covers_ids` takes the conclusion of `Order.zero_ids` and a commitment
  to all IDs before a block is revealed. With unlimited capacity it
  compares rounds on the [same assignment](../docs/theory.md#comparing-rounds-on-one-assignment).
- [Order](SameVerdict/Order.lean) uses [finite permutation sums](SameVerdict/Counting/Orbit.lean)
  to compare arbitrary ID choices. Read `Order.success_count` for deadline
  probabilities and `Order.zero_ids` with `bill_of_ids` for the exact ID
  restriction. [`Order.legal_of_mean`](SameVerdict/Rounds/Optimality.lean)
  uses a full-support hypothesis for equality in mean cost.

### Wins, ties and losses

- [Cutoff](SameVerdict/Cutoff.lean) and [Panel](SameVerdict/Panel.lean)
  derive the two gaps and the stronger `Cutoff.minimax_exit`.
  [Dispatch](SameVerdict/Dispatch.lean) proves `Cutoff.trace_eq_greedy`,
  `trace_bill` and `trace_verdict` for the executable Lean rule.
- [Test](SameVerdict/Sign/Test.lean) and [Calibration](SameVerdict/Sign/Calibration.lean)
  give `Level.valid_iff` and `Level.calibrated_cutoff`.
  [Sampling](SameVerdict/Sign/Sampling.lean) and [Classification](SameVerdict/Sign/Classification.lean)
  connect the sample to `Classification.audit_size` and `census`.
- [Benchmark](SameVerdict/Counting/Benchmark.lean) proves `ByCounts.merge`
  and `Words.dispatch_sum`. [`Words.population`](SameVerdict/Counting/Words.lean)
  counts full populations. [`Cutoff.draw_deadline` and `sample_minimax`](SameVerdict/Counting/Population.lean)
  relate those counts to shuffled IDs.
- [Static](SameVerdict/Counting/Static.lean) gives `Cutoff.fixed_mean`.
  [Tails](SameVerdict/Rounds/Tails.lean) and [Sign](SameVerdict/Rounds/Sign.lean)
  bound adaptive rounds under the [regularity assumptions](../docs/rounds.md).

## Scope

The model uses finite words and exact arithmetic. Uniform laws appear as
counts with denominators cleared. The round bounds use real inequalities
on finite sums. Python sampling, binary search, payments, replay and
the [numerical benchmark](../docs/protocol.md) are outside the proof.
In particular, the 99% deadline comes from Python evaluation of proved
counting identities.
