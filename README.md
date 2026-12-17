# SameVerdict

**Buy the same labels in fewer rounds.**

Should you replace a classifier? Freeze the decision you would make with
a full panel of labels. SameVerdict orders as many labels together as
the earliest possible decision permits. By default it buys exactly the
prefix a one-at-a-time reviewer would read, and returns the full panel's
verdict on every input.

Consider a majority vote that finishes 512 to 511. Almost every vote
is needed. The opportunity is to save **waits**. In a uniformly random
order, the best fixed checkpoints need **511.00 rounds** on average.
Adaptive batches need **11.60**. Both stop at the same vote on every order.

| How votes are ordered | Mean votes bought | Mean rounds | Worst rounds |
| --------------------- | ----------------: | ----------: | -----------: |
| One at a time         |          1,022.00 |    1,022.00 |        1,023 |
| Fixed checkpoints     |          1,022.00 |      511.00 |          512 |
| Adaptive batches      |          1,022.00 |       11.60 |          512 |
| Entire panel at once  |          1,023.00 |        1.00 |            1 |

These are [exact counts](docs/protocol.md), rounded for display. Only the
evaluator knows the final tally. The first three methods attain the
[minimum mean cost](docs/theory.md#the-minimum-price-of-an-exact-decision)
among buyers required to be correct on every assignment. Buying everything
at once gives up the guarantee on individual bills.

**Could choosing voters in a different order save more?** With equal
prices and no side information, every exact buyer who never exceeds the
serial bill must buy [the very same set of IDs](docs/theory.md#zero-allowance-forces-the-same-ids)
on each assignment. With enough capacity the largest safe set is
unique and [finishes as early as possible](docs/theory.md#comparing-rounds-on-one-assignment)
even on that same assignment.

[Theory](docs/theory.md) · [Lean proofs](formal/README.md) · [Model comparison](docs/sign-test.md) · [Benchmark](docs/protocol.md) · [Development](AGENTS.md)

## Try it

From the checkout, start Python with [uv](https://docs.astral.sh/uv/).
The library uses only the Python 3.15 standard library.

```sh
uv run --locked python
```

Each call to `buy` receives one complete order. Return only the answers
purchased in that call.

```python
from sameverdict import Plan, Rule, run, verify

votes = (1, 1, -1, -1, 1, 1, -1)
plan = Plan(Rule.threshold(7, 4), tuple(range(7)))


def buy(ids):
    return {i: votes[i] for i in ids}


receipt = run(plan, buy)
assert receipt.approved
assert (receipt.rounds, receipt.labels, receipt.cost) == (2, 6, 6)
verify(plan, receipt, dict(enumerate(votes)))
```

Four votes are needed for either side to win. Order four. They split
two to two, so two more are safe. Both favor the challenger. The seventh
vote can no longer change the decision.

## Should we switch classifiers?

Freeze both predictions on the same finite batch. A label can change the
difference in error counts only where the predictions disagree.
`Plan.compare` draws up to `budget` disagreements uniformly without
replacement and freezes their order. A third class makes the vote a tie.

```python
from sameverdict import Plan, run, verify

old = {1: "oak", 2: "ash", 3: "ash", 4: "ash"}
new = {1: "oak", 2: "elm", 3: "elm", 4: "elm"}
labels = {2: "elm", 3: "elm", 4: "fir"}

plan = Plan.compare(old, new, budget=3)
receipt = run(plan, lambda ids: {i: labels[i] for i in ids})
assert receipt.approved and receipt.labels <= 3
verify(plan, receipt, labels)
```

If the challenger ties or worsens whole-batch 0–1 loss, the default
[finite sign test](docs/sign-test.md) approves it with probability at
most 5% over the draw. With a census it decides strict improvement exactly.
Batching preserves every panel verdict, including mistakes. Retaining
the incumbent can simply mean the test lacked evidence.

## Choose a schedule

Keep the original `plan`. Use `dataclasses.replace(plan, ...)` to compare
schedules on the same draw.

| Option         | Meaning                                                                                           |
| -------------- | ------------------------------------------------------------------------------------------------- |
| `capacity=1`   | Read one unit per feedback round.                                                                 |
| `static=True`  | Fix checkpoints before seeing any answers.                                                        |
| `extra=3`      | Allow up to three price units beyond serial stopping **over the whole run**. The default is zero. |
| `prices=(...)` | Charge one positive integer price per unit. The default is one per label.                         |

A plain ID buys a vote (`1`, `0` or `-1`). A `Pair(old_id, new_id)` buys
both scores together, with the higher score winning. Capacity counts units.
Store the frozen inputs, ordered plan and receipt locally. `verify` checks
the purchases, source answers, charge and first eligible stop against the
supplied plan. The reader must charge the entire request atomically.

## Price a deadline before buying labels

Suppose you sample 64 of 512 disagreements at the default level. You have
**six rounds**. How many extra labels should you allow over serial stopping?

- **Two** suffice to finish in six rounds on at least 99% of uniform draws,
  for every fixed population of wins, ties and losses.
- **Six** are necessary and sufficient to guarantee six rounds on every
  possible draw. Even then the total bill stays within 64 labels.

```python
from sameverdict import Rule, Schedule

rule = Rule.sign_test(512, 64)
schedule = Schedule((1,) * rule.size)
assert schedule.extra_for(rule.minimum, rounds=6) == 6

# After 10 wins and 16 losses, how much would three more rounds require?
gap = min(rule.gaps(10, 0, 16))
remaining = Schedule(schedule.prices[26:])
assert remaining.extra_for(gap, rounds=3) == 9
```

Both answers come from the [same price](docs/theory.md#the-price-of-a-deadline)
on each order. Take the largest population-specific 99th percentile,
or the maximum over all orders for a hard guarantee. A late run keeps
its original rule and continues to the first decisive response.

For any nonconstant symmetric decision on all words, let $d$ be the
fewest answers that could ever force a verdict on a panel of size $m$.
With unit prices, unlimited capacity and allowance $e$, **$r$ rounds
suffice exactly when** $r(e+1)\ge m-d+1$. The [proof](docs/theory.md#one-number-determines-the-hard-deadline)
also covers changing capacities and shows how to check the remaining
deadline after each response. Python implements the win, tie and loss
rules with constant capacity.

## Check the claims

Run the exact benchmark without data downloads or a random seed.

```sh
uv run --locked python -m benchmarks
```

The [Lean 4 proofs](formal/README.md) connect the full-panel decision to
actual finite vote sequences, batch endpoints, error control and round
bounds. [The 64-label example](formal/SameVerdict/Example.lean) proves the
hard price of six. The [Python benchmark](docs/protocol.md#pricing-a-deadline)
computes the 99% price of two using the proved counting identities.
Lean checks the mathematics. The Python package and its I/O are tested
separately.

## Earlier studies

This development version replaces the v0.3 API. The signed
[v0.3.0 snapshot](https://github.com/romeoahmed/sameverdict/tree/v0.3.0)
preserves the selective-prediction audits, original lockfile,
[protocol](https://github.com/romeoahmed/sameverdict/blob/v0.3.0/docs/protocol-v0.3.md)
and [study results with reproduction commands](https://github.com/romeoahmed/sameverdict/blob/v0.3.0/docs/prospective.md).
