# SameVerdict

**Can we decide whether to switch models in fewer rounds with the same labels?**

SameVerdict batches label requests while preserving the verdict of a
fixed test on the **entire panel**. By default it buys exactly the labels
a one-at-a-time review would need, in the same order.

At each step, SameVerdict requests the largest batch that stays within
budget for every possible continuation. This [minimizes rounds on
each input](docs/scheduling.md#the-price-of-a-deadline) among schedules
that preserve the verdict under the same order, capacity and spending cap.

Across 95 model pairs in [Arena Human Preference](docs/experiments.md),
fixed checkpoints averaged **26.86 rounds** and adaptive batching
**5.74**. Both bought the same votes on each draw, averaging **52.43**.
One round is one request and reply, regardless of elapsed time.

For each pair we counted all ordered samples of 64 votes under uniform
sampling without replacement and unlimited capacity. Even with only the test rules and
[serial stops and verdicts](docs/experiments.md#what-can-be-guaranteed-from-the-log-alone),
we could bound the mean saving between **2.30 and 23.43 rounds**.

[Try it](#try-it) · [Compare classifiers](#compare-classifiers) · [Offline report](docs/experiments.md#explore-the-results) · [Paper](paper/paper.tex) · [Mathematics](docs/scheduling.md) · [Lean proofs](formal/README.md)

## Try it

Four wins decide a seven-vote majority. After a 2–2 split, neither
side can win on the next vote, so we can request two votes at once.
Fixed checkpoints must also handle a 3–1 split, where one vote could
decide the result.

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

Each `buy` call commits to the whole batch. Return one answer per
requested ID, using 1, 0 and −1 for win, tie and loss. `Rule.threshold`
counts only wins. Given trusted answers for the purchased IDs, `verify`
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

The challenger makes two fewer errors across the **whole batch**,
exceeding the margin of one. Reviewing all disagreements gives an exact
comparison. On a smaller uniform sample, the default [conditional sign
test](docs/sign-test.md) limits false approvals to 5%. Retention can
mean the evidence was inconclusive.

Choose the margin and panel size before sampling. With 512 disagreements
and zero margin, a 64-label panel can have just **22.92% power** even
when the challenger saves 64 errors. To guarantee 80% power at that
gain or better, the default test needs a **panel of 232**.
Applying the 5% limit [after averaging over the number of ties](docs/power.md)
within each null population brings that minimum to **228**.
`Rule.lead(228, 19)` approves when sampled wins exceed sampled losses
by at least 19.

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

Build the [paper](paper/paper.tex) with TeX Live 2026 from the repository root.
The figure data are included. No study downloads are needed.

```sh
latexmk -cd -lualatex -outdir=build paper/paper.tex
```

Open `paper/build/paper.pdf` to read the result.

| Question                                        | Where to look                                                                                                    |
| ----------------------------------------------- | ---------------------------------------------------------------------------------------------------------------- |
| Why is the next batch optimal in a fixed order? | [Scheduling](docs/scheduling.md) and [choosing IDs](docs/query-order.md)                                         |
| What if the original order was lost?            | [Sharp bounds from serial logs](docs/serial-logs.md)                                                             |
| How many slots should I reserve?                | [Capacity calendars](docs/capacity.md)                                                                           |
| When can I expect a decision?                   | [Exact counts](docs/benchmarks.md), [finite bounds](docs/finite-rounds.md) and [budget estimates](docs/rates.md) |
| Do the savings hold on other tasks?             | [Classification, translation and preference results](docs/experiments.md)                                        |

[Lean 4 proof index](formal/README.md) · [Related work](docs/references.md) · [Development guide](AGENTS.md)

## License

SameVerdict is licensed under the [Apache License 2.0](LICENSE).
