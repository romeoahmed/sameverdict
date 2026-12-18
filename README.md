# SameVerdict

**How many rounds can you save with the same labels and the same verdict?**

SameVerdict is a Python library for votes and model comparisons. It
batches label requests and stops as soon as the full panel’s verdict
is certain. By default, it buys **exactly the same labels** you would
request one at a time in the same order.

Each batch takes one round. If every possible outcome requires at
least four more labels, you can request all four at once. SameVerdict
uses the answers to decide how many labels to request next.

In a 512–511 vote, almost every vote is needed. Under a uniform shuffle,
adaptive batching cuts the mean from **511 rounds with fixed checkpoints
to 11.60**, with no extra labels.

| Request schedule     | Mean votes bought | Mean rounds | Worst rounds |
| -------------------- | ----------------: | ----------: | -----------: |
| One at a time        |          1,022.00 |    1,022.00 |        1,023 |
| Fixed checkpoints    |          1,022.00 |      511.00 |          512 |
| Adaptive batches     |          1,022.00 |       11.60 |          512 |
| Entire panel at once |          1,023.00 |        1.00 |            1 |

These [exact counts](docs/protocol.md) use equal prices and unlimited
capacity. Means are rounded. Only the evaluator knows the tally.
The first three schedules stop at the same vote on every order.

For odd majorities, a one-vote lead is the slowest tally under a
uniform shuffle. With no extra labels the adaptive [99% deadline](docs/finite-rounds.md)
is at most $\lceil\log_2 m\rceil+7$ rounds for **every tally** of $m$
votes. At 1,023 votes, 17 rounds are necessary and sufficient. At
1,000,001 votes, 27 suffice and the mean is below 22.5. The guarantee
for an arbitrary order can be much longer.

[Model comparison](#should-we-switch-classifiers) · [Power](docs/design.md) · [Deadlines](#price-a-deadline-before-buying-labels) · [Theory](docs/theory.md) · [Study protocol](docs/study.md) · [Lean 4](formal/README.md) · [References](docs/references.md)

## Try it

From the checkout, run `uv run --locked python` with [uv](https://docs.astral.sh/uv/).
See [pyproject.toml](pyproject.toml) for the Python requirement. There
are no runtime dependencies outside the standard library.

Your `buy` function receives a tuple of distinct IDs. Charge the whole
request together and return a mapping with exactly those IDs. Use
1 for a win, 0 for a tie and −1 for a loss.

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

Either side needs four votes to win. The first batch splits 2–2, so
at least two more votes are needed. Both favor the challenger and the
seventh vote cannot change the outcome.

Now swap votes three and five. The first batch splits 3–1, so the
very next vote could decide the result. The fourth win still comes on
vote six, this time in **three rounds instead of two**.

## Should we switch classifiers?

Freeze both classifiers’ predictions on the same batch. Only
disagreements affect the difference in error counts. `Plan.compare`
samples up to `budget` disagreements uniformly without replacement
and fixes their order. In this example the classifiers agree on row 1,
so it needs no label. Both are wrong on row 4, which counts as a tie.

```python
from sameverdict import Plan, run, verify

old = {1: "oak", 2: "ash", 3: "ash", 4: "ash"}
new = {1: "oak", 2: "elm", 3: "elm", 4: "elm"}
labels = {2: "elm", 3: "elm", 4: "fir"}

plan = Plan.compare(old, new, budget=3, margin=1)
receipt = run(plan, lambda ids: {i: labels[i] for i in ids})
assert receipt.approved and receipt.labels <= 3
verify(plan, receipt, labels)
```

The challenger makes two fewer errors. To pass, the reduction across
the whole batch must **exceed** `margin` (zero by default). On 10,000
rows, `margin=50` requires an improvement of more than half a percentage
point, however many predictions differ. Sampling all disagreements
gives an exact comparison.

With a smaller panel the [finite-population sign test](docs/sign-test.md)
limits the chance of approving a challenger that saves at most the
specified margin to 5% by default. Retention may mean insufficient
evidence. Batching preserves the sampled verdict and its error rates.

### How large should the panel be?

Suppose there are 512 disagreements. At zero margin a 64-label panel
can have only **22.92% power** even when the challenger saves 64 errors.
For at least 80% power whenever it saves 64 or more, the default test
needs **232** labels in the panel. With a margin of 16 it needs **303**.
Early stopping can leave part of that panel unread.

The [design calculation](docs/design.md) explains why one additional
label can reduce power. It also gives an overall test that reaches the
same target at **228** labels for zero margin. The default test controls
false approvals separately at each non-tie count. The overall test
averages over that count and can change which panels pass. Choose the
test and panel size before sampling.

## Choose a schedule

Use `dataclasses.replace(plan, ...)` to compare schedules on the same
draw. Preserve the [random order](docs/protocol.md#what-the-randomization-buys)
when relying on a round quantile. The verdict and spending cap hold
for every order.

| Option         | Meaning                                                                                           |
| -------------- | ------------------------------------------------------------------------------------------------- |
| `capacity=1`   | Read one unit per feedback round.                                                                 |
| `static=True`  | Fix checkpoints before seeing any answers.                                                        |
| `extra=3`      | Allow up to three price units beyond serial stopping **over the whole run**. The default is zero. |
| `prices=(...)` | Charge one positive integer price per unit. The default is one per label.                         |

A `Pair(old_id, new_id)` buys two numeric scores together. The higher
score wins. A pair counts as one unit of capacity and costs two labels
by default.

Keep the plan and receipt. Given trusted source values for the purchased
IDs, `verify` replays the requests and checks the answers, stopping round,
charge and verdict.

## Price a deadline before buying labels

Sample 64 of 512 disagreements at the default level and zero margin.
Each label costs one unit and batch size is unlimited. How much extra
budget above the serial bill buys a decision in **six rounds**?

| Required guarantee                                          | Minimum allowance | Calculation                                                                |
| ----------------------------------------------------------- | ----------------: | -------------------------------------------------------------------------- |
| At least 99% of uniform ordered draws from every population |                 2 | [Exact counts](docs/protocol.md#pricing-a-deadline)                        |
| Every possible panel and order                              |                 6 | [Worst-case bound](docs/theory.md#one-number-determines-the-hard-deadline) |

The first guarantee depends on the order. Allowing one more label
makes the deadline [over 50 times more tolerant of ordering bias](docs/protocol.md#how-much-ordering-bias-can-a-deadline-tolerate)
when the sampled subset stays uniform.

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

### What can past reviews tell us?

The seven-vote example shows why a serial stopping point alone cannot
predict the exact number of rounds. It does give [sharp bounds](docs/theory.md#what-if-we-already-have-a-log-of-serial-stops).
For the 64-label test, if every serial review needed the last label,
adaptive review could take as few as **7 rounds** or as many as **39**
with no extra labels and unlimited capacity.

If the logs also record the verdict, they give a [sharp upper bound
on approvals by a deadline](docs/design.md#a-fixed-test).

### Getting an approval on time

A timely verdict can still mean retention. In the 64-label example
with two extra labels allowed, the minimum probability of [approval
within six rounds](docs/protocol.md#will-the-challenger-pass-by-the-deadline)
for a gain of at least 64 errors is just **22.72%**.

For a binary task where disagreements cannot tie, the overall test
can reach **80% timely approval** under uniform ordered sampling.
At the same gain target, level and zero margin, 228 panel slots and a
threshold of 124 wins require **five** extra labels above serial review.
A guarantee of either verdict on every order needs **twenty**. With
230 slots and a threshold of 125 wins, the [timely approval allowance](docs/design.md#which-budget-buys-timely-approval)
drops to **four**.

What if each round has limited space? With six rounds and overall
size control, [37 slots per round cannot meet this target](docs/design.md#can-a-larger-allowance-overcome-limited-capacity)
at any allowance. **38 suffice** with enough allowance, even when
ties are possible and the test is designed for them.

## Can choosing different IDs help?

The Python dispatcher follows the frozen order. The [analysis](docs/query-order.md)
also covers buyers who choose any fresh IDs. Assume a symmetric verdict,
all assignments possible and no side information about the answers.

- **Zero allowance.** With any positive prices, an exact buyer that
  never exceeds the serial bill must buy [the same set of IDs](docs/query-order.md#zero-allowance-forces-the-same-ids)
  as the serial reviewer on each assignment.
- **Priority requests.** To guarantee a particular first batch, reserve
  [the cost of its IDs beyond the earliest possible stop $d$](docs/query-order.md#the-cost-of-a-prescribed-first-block).
  For three-of-five majority with prices $(10,10,10,1,1)$, the first
  three cost 30 and need no allowance. Requesting the last two first
  costs 2 and requires 2 extra.

## Reproduce the results

Run `uv run --locked python -W error -m benchmarks` to compute the
[benchmark tables](docs/protocol.md) without downloads or random draws.
Python evaluates the numerical certificates. [Lean](formal/README.md)
proves the underlying guarantees, including the [budgets of six and nine](formal/SameVerdict/Example.lean).
The [round analysis](docs/rounds.md) explains how the rate changes
with the margin. See the [development guide](AGENTS.md) for focused checks.

The [external study protocol](docs/study.md) describes how to compare
fixed and adaptive schedules at equal label cost on OpenML classification
tasks and WMT translation ratings.

## Earlier studies

The signed
[v0.3.0 snapshot](https://github.com/romeoahmed/sameverdict/tree/v0.3.0)
preserves the selective-prediction audits, original lockfile,
[protocol](https://github.com/romeoahmed/sameverdict/blob/v0.3.0/docs/protocol-v0.3.md)
and [study results with reproduction commands](https://github.com/romeoahmed/sameverdict/blob/v0.3.0/docs/prospective.md).
