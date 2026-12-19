# SameVerdict

**Can we decide whether to switch models in fewer rounds with the same labels?**

Fix a test and an ordered panel. SameVerdict uses each reply to size
the next request. By default it buys exactly the labels a one-at-a-time
review would need, in the same order. It returns the verdict of the
**entire panel**.

Among schedules that follow this order and respect the same spending
cap on every input, adaptive batching [minimizes the number of rounds
on each input](docs/scheduling.md#the-price-of-a-deadline).

One round is one request and reply. Across 95 model pairs in
[Arena Human Preference](docs/experiments.md), fixed checkpoints took
**26.86 rounds** on average. Adaptive batching took **5.74**. Both
schedules bought **52.43 votes** per draw on average.

We counted all uniformly ordered samples of 64 recorded votes per
pair, with no limit on batch size. Suppose we knew each test but kept
only the [serial stops and verdicts](docs/experiments.md#what-can-be-guaranteed-from-the-log-alone).
These records alone would put the mean saving between **2.30 and
23.43 rounds**. Figures are rounded. Actual waiting time depends on
how labels are collected.

[Try it](#try-it) · [Compare classifiers](#compare-classifiers) · [Offline report](docs/experiments.md#explore-the-results) · [Mathematics](docs/scheduling.md) · [Lean proofs](formal/README.md)

## Try it

Four wins decide a seven-vote majority. The first four votes split 2–2,
so **no single next vote can decide**. A reviewer who knows the split
can ask for two votes at once. A schedule fixed in advance must also
handle a 3–1 split, where just one more vote could settle the question.

| Schedule          | Requests on the same order | Votes bought | Rounds |
| ----------------- | -------------------------- | -----------: | -----: |
| One at a time     | `+` `+` `−` `−` `+` `+`    |            6 |      6 |
| Fixed checkpoints | `++−−` `+` `+`             |            6 |      3 |
| Adaptive batches  | `++−−` `++`                |            6 |      2 |

From a checkout, start `uv run --locked python` with [uv](https://docs.astral.sh/uv/).
The [library](src/sameverdict/) uses only the Python standard library.

```python
from dataclasses import replace

from sameverdict import Plan, Rule, run, verify

votes = (1, 1, -1, -1, 1, 1, -1)
plan = Plan(Rule.threshold(7, 4), tuple(range(7)))


def buy(ids):
    return {i: votes[i] for i in ids}


adaptive = run(plan, buy)
fixed = run(replace(plan, static=True), buy)
assert adaptive.approved and fixed.approved
assert adaptive.labels == fixed.labels == 6
assert (adaptive.rounds, fixed.rounds) == (2, 3)
verify(plan, adaptive, dict(enumerate(votes)))
```

Each call to `buy` purchases all requested IDs before using any reply.
Return exactly those IDs. Direct votes use 1, 0 and −1 for win, tie and
loss. `Rule.threshold` counts only wins toward the target. Keep the
plan and receipt. With trusted answers for the purchased IDs, `verify`
replays the requests, charges and verdict.

## Compare classifiers

Fix both sets of predictions on the same rows. Under 0–1 loss, agreements
cancel. `Plan.compare` samples up to `budget` disagreements uniformly
without replacement. Reuse the plan to compare schedules on the same draw.
In the example, row 1 needs no label. On row 4 the classifiers disagree
but both are wrong, so the label gives a tie.

```python
from sameverdict import Plan, run, verify

old = {1: "oak", 2: "ash", 3: "ash", 4: "ash"}
new = {1: "oak", 2: "elm", 3: "elm", 4: "elm"}
labels = {2: "elm", 3: "elm", 4: "fir"}

plan = Plan.compare(old, new, budget=3, margin=1)
receipt = run(plan, lambda ids: {i: labels[i] for i in ids})
assert receipt.approved
verify(plan, receipt, labels)
```

The challenger saves two errors, exceeding the margin of one. The
margin counts errors on the **whole batch**. With all disagreements in
the panel, this comparison is exact. On a smaller panel, the default
[conditional sign test](docs/sign-test.md) limits false approvals to
5% under uniform sampling. Retaining the incumbent can mean the evidence
was inconclusive.

Choose the margin and panel size before sampling. With 512 disagreements
and zero margin, a 64-label panel can have just **22.92% power** even
when the challenger saves 64 errors. The default test needs a
[panel of 232](docs/power.md) to guarantee 80% power at that gain or
better. Batching preserves the power of the chosen test.

## Plan a deadline

`budget` limits the panel. `capacity` limits the units in one request.
`extra` limits spending above serial stopping **over the entire run**.
A unit costs one by default. A `Pair(old_id, new_id)` buys both scores
in one slot at a default cost of two. Higher scores win. Use `prices`
for other positive integer costs in panel order. A receipt counts raw
answers in `labels` and price units in `cost`.

For the 64-of-512 test with unit prices, zero margin and unlimited
capacity, a six-round guarantee on **every order** costs six extra labels.

```python
from sameverdict import Rule, Schedule

rule = Rule.sign_test(512, 64)
schedule = Schedule((1,) * rule.size)
assert schedule.extra_for(rule.minimum, rounds=6) == 6
```

With [uniform ordered sampling](docs/benchmarks.md#pricing-a-deadline),
two extra labels suffice for 99% coverage on every population. A late
review continues to the same verdict. Sorting the sample can change
that deadline probability even when it preserves the test.

## Explore the evidence

| Question                                        | Where to look                                                                                                    |
| ----------------------------------------------- | ---------------------------------------------------------------------------------------------------------------- |
| Why is the next batch optimal in a fixed order? | [Scheduling](docs/scheduling.md) and [choosing IDs](docs/query-order.md)                                         |
| What if the original order was lost?            | [Sharp bounds from serial logs](docs/serial-logs.md)                                                             |
| How many slots should I reserve?                | [Capacity calendars](docs/capacity.md)                                                                           |
| When can I expect a decision?                   | [Exact counts](docs/benchmarks.md), [finite bounds](docs/finite-rounds.md) and [budget estimates](docs/rates.md) |
| Do the savings hold on other tasks?             | [Classification, translation and preference results](docs/experiments.md)                                        |

[Lean 4 proof index](formal/README.md) · [Related work](docs/references.md) · [Development guide](AGENTS.md)
