# SameVerdict

**Get the full panel's verdict in fewer rounds of labeling.**

Fix the decision rule and the order of the labels you could buy. A
serial reviewer reads one label at a time until the remaining labels
cannot change the decision. SameVerdict requests several labels at
once. By default it buys exactly the same labels as the reviewer on
every input. Each request and its answers count as one round.

In a 512–511 majority vote, almost every vote matters. With the votes in
uniformly random order, adaptive batches cut the mean from **511 rounds
with fixed checkpoints to 11.60**, without buying an extra vote.

| Request schedule     | Mean votes bought | Mean rounds | Worst rounds |
| -------------------- | ----------------: | ----------: | -----------: |
| One at a time        |          1,022.00 |    1,022.00 |        1,023 |
| Fixed checkpoints    |          1,022.00 |      511.00 |          512 |
| Adaptive batches     |          1,022.00 |       11.60 |          512 |
| Entire panel at once |          1,023.00 |        1.00 |            1 |

The table shows [exact counts](docs/protocol.md) rounded for display,
with equal prices and unlimited capacity. Only the evaluator knows the
tally. The first three schedules stop at the same vote on every order.
Requesting all votes at once can cost more than serial review.

[Model comparison](#should-we-switch-classifiers) · [Deadline planning](#price-a-deadline-before-buying-labels) · [Theory](docs/theory.md) · [Lean proofs](formal/README.md) · [Development](AGENTS.md)

## Try it

From the checkout, run `uv run --locked python` with [uv](https://docs.astral.sh/uv/).
See [pyproject.toml](pyproject.toml) for the Python requirement. There
are no runtime dependencies outside the standard library.

Your `buy` function receives a tuple of IDs. Charge the whole request
together and return a mapping with exactly those IDs.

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

Four votes decide the outcome. The first four split 2–2, so the next
batch asks for two votes. Both favor the challenger. The seventh vote
cannot change the result.

## Should we switch classifiers?

Fix two classifiers' predictions on the same batch. Only disagreements
can change the difference in error counts. `Plan.compare` samples up to
`budget` of them uniformly without replacement and freezes their order.
If both predictions are wrong, the vote is a tie.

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

Here the panel includes all three disagreements. The challenger wins
two and ties one. With all disagreements in the panel, the rule approves
exactly when the challenger makes fewer errors on the whole batch.

With a smaller panel, the default [finite-population sign test](docs/sign-test.md)
limits the probability of approving a tied or worse challenger to 5%
over the draw. Batching preserves the sampled verdict, including any
error. Retention can mean insufficient evidence.

## Choose a schedule

Keep the original `plan`. Use `dataclasses.replace(plan, ...)` to compare
schedules on the same draw.

| Option         | Meaning                                                                                           |
| -------------- | ------------------------------------------------------------------------------------------------- |
| `capacity=1`   | Read one unit per feedback round.                                                                 |
| `static=True`  | Fix checkpoints before seeing any answers.                                                        |
| `extra=3`      | Allow up to three price units beyond serial stopping **over the whole run**. The default is zero. |
| `prices=(...)` | Charge one positive integer price per unit. The default is one per label.                         |

A plain ID buys a vote (`1`, `0` or `-1`). A `Pair(old_id, new_id)`
buys two numeric scores together. The higher score wins. A pair counts
as one unit of capacity and costs two labels by default.

Keep the plan and receipt. Given trusted source values for the purchased
IDs, `verify` replays the requests and checks the answers, stopping round,
charge and verdict.

## Price a deadline before buying labels

Sample 64 of 512 disagreements at the default level. Each label costs
one unit and batch size is unlimited. How much extra budget above the
serial bill do you need to finish in **six rounds**?

| Required guarantee                                 | Minimum allowance | Calculation                                                                |
| -------------------------------------------------- | ----------------: | -------------------------------------------------------------------------- |
| At least 99% of random draws from every population |                 2 | [Exact counts](docs/protocol.md#pricing-a-deadline)                        |
| Every possible panel and order                     |                 6 | [Worst-case bound](docs/theory.md#one-number-determines-the-hard-deadline) |

For the second guarantee, let $d$ be the fewest labels that could ever
force a decision on a panel of size $m$. A nonconstant symmetric rule
on all possible inputs can finish in $r$ rounds with allowance $e$
exactly when $r(e+1)\ge m-d+1$. Here $d=26$, so $6(e+1)\ge39$.

```python
from sameverdict import Rule, Schedule

rule = Rule.sign_test(512, 64)
schedule = Schedule((1,) * rule.size)
assert schedule.extra_for(rule.minimum, rounds=6) == 6

# A different run has reached 10 wins and 16 losses.
gap = min(rule.gaps(10, 0, 16))
remaining = Schedule(schedule.prices[26:])
assert remaining.extra_for(gap, rounds=3) == 9
```

In the second scenario, at least ten of the 38 unread labels are
needed to decide. A [three-round guarantee](docs/theory.md#check-the-remaining-deadline-during-a-run)
requires $3(e+1)\ge38-10+1$, so $e\ge9$. Keep the original allowance
fixed. If the deadline slips, continue until the verdict is forced.

## Can choosing different IDs help?

The Python dispatcher follows the frozen order. The [analysis](docs/theory.md#what-if-buyers-can-choose-any-ids)
also covers buyers who choose any fresh IDs. Assume a symmetric verdict,
all assignments possible and no side information about the answers.

- **Zero allowance.** With any positive prices, an exact buyer that
  never exceeds the serial bill must buy [the same set of IDs](docs/theory.md#zero-allowance-forces-the-same-ids)
  as the serial reviewer on each assignment.
- **Priority requests.** To guarantee a particular first batch, reserve
  [the cost of its IDs beyond the earliest possible stop $d$](docs/theory.md#the-cost-of-a-prescribed-first-block).
  For three-of-five majority with prices $(10,10,10,1,1)$, the first
  three cost 30 and need no allowance. Requesting the last two first
  costs 2 and requires 2 extra.

## Reproduce the results

Run `uv run --locked python -m benchmarks` to compute the
[benchmark tables](docs/protocol.md) without downloads or random draws.
[Lean](formal/README.md) proves the scheduling and counting identities,
including the [worst-case budgets of six and nine](formal/SameVerdict/Example.lean).
Python computes the 99% deadline. Its implementation is tested separately.

## Earlier studies

This development version replaces the v0.3 API. The signed
[v0.3.0 snapshot](https://github.com/romeoahmed/sameverdict/tree/v0.3.0)
preserves the selective-prediction audits, original lockfile,
[protocol](https://github.com/romeoahmed/sameverdict/blob/v0.3.0/docs/protocol-v0.3.md)
and [study results with reproduction commands](https://github.com/romeoahmed/sameverdict/blob/v0.3.0/docs/prospective.md).
