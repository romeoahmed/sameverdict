# Measuring rounds and labels

[Overview](../README.md) · [Test design](design.md) · [Scheduling](theory.md) · [Evaluator](../benchmarks/)

## Reproduce the mathematical benchmark

```sh
uv run --locked python -W error -m benchmarks --csv runs/benchmark.csv
```

The [evaluator](../benchmarks/__main__.py) counts outcomes without
downloads or random draws. The optional CSV gives exact means and
round quantiles by panel histogram and allowance. To check only
[power](design.md) or the [finite tail bound](finite-rounds.md), run
the corresponding module.

```sh
uv run --locked python -W error -m benchmarks.power
uv run --locked python -W error -m benchmarks.tails
```

Compare serial review, fixed checkpoints and adaptive batches on the
same order. Use unit prices, unlimited capacity and allowances of zero
and three labels above the serial bill.

| Case                                                          | Panels                                        | Question                                               |
| ------------------------------------------------------------- | --------------------------------------------- | ------------------------------------------------------ |
| Majority by one vote                                          | $m=2^k-1$ for $k=4,\ldots,10$                 | What can batching save when almost every vote matters? |
| [Sign test](sign-test.md) with $N=512$, $m=64$, $\alpha=1/20$ | All 2,145 triples of win, tie and loss counts | How do ties affect rounds and cost?                    |

### Counting orders without simulating them

For each final histogram, average over all distinct orderings. The
dispatcher sees only purchased votes. The evaluator groups prefixes
by length, wins, ties and rounds. Losses follow from the other counts.

Suppose a state represents $n$ prefixes with $L$ labels bought in total.
A batch of size $j$ adds one round. For an increment of $u$ wins, $v$
ties and $j-u-v$ losses, add the following to the destination state.

$$
M=\binom ju\binom{j-u}v,\qquad
\Delta n=Mn,\qquad \Delta L=M(L+jn).
$$

After a decision, the evaluator appends unread symbols one at a time
without charging labels or rounds. Every word reaches its final
histogram exactly once. For majority, discard paths that cannot reach
the specified counts. Dividing by the final number of words gives
the mean cost and the probability of each round count.

Two facts justify this compression. With the same checkpoint, counts
and round index, a common unread suffix produces identical future orders.
Permuting answers within one committed block also preserves **all** order
endpoints. See [`ByCounts.merge` and `Words.dispatch_sum`](../formal/SameVerdict/Counting/Blocks.lean).

### Reading the results

For a 512–511 majority the exact mean number of votes purchased at zero
allowance is $512\cdot1024/513$. The [fixed schedule](rounds.md#fixed-checkpoints-and-a-counterexample)
takes that many rounds minus 511. The adaptive mean is 11.60 rounds
and the 99th percentile is 17. The [lower certificate](finite-rounds.md#finite-checks)
already rules out 16 without counting the entire round distribution.
By [binary tail monotonicity](finite-rounds.md#the-exact-worst-binary-tallies),
these are the largest adaptive mean and 99th percentile over every
tally of 1,023 binary votes. The worst order still takes 512 rounds.
For example, start with 511 wins, follow with 511 losses and end with
a win. After the first order the approval gap stays at one.

At zero allowance the highest adaptive mean over sign-test histograms is
$26941/2928\approx9.2012$ rounds at 4 wins, 60 ties and 0 losses. Every
fixed population under uniform panel sampling mixes these conditional
means, so its expected rounds are below 9.202. A particular order can
still require [39 rounds](theory.md#one-word-makes-every-checkpoint-tight).

| Extra labels allowed | Histograms with fewer mean rounds than fixed | Histograms with more mean labels than fixed |
| -------------------: | -------------------------------------------: | ------------------------------------------: |
|                    0 |                                        2,139 |                                           0 |
|                    3 |                                        2,079 |                                       1,642 |

Each histogram counts once in this table, regardless of how likely it
is under sampling. The columns can overlap. For example, on 64 ties
with allowance three, adaptive batching buys 63 labels in five rounds.
Fixed checkpoints buy 61 in nine. Both retain the incumbent. Saving
four rounds costs two labels.

## Pricing a deadline

For the 64-label sign test at zero allowance, the 99% deadline depends
on what is fixed **before** the randomization.

- **14 rounds** cover at least 99% of orders within each possible panel
  histogram.
- **12 rounds** cover at least 99% of ordered samples from each possible
  population of 512. Sampling determines the weights of the panel
  histograms. No population concentrates enough probability on slow
  orders to push its 99th percentile above 12.

The [calculation](../benchmarks/deadlines.py) covers all
$\binom{514}{2}=131{,}841$ population histograms. The hard limit covers
every order. The 99% deadline $r$ is the first round for which the
maximum miss probability is at most 1%. Each probability column takes
its own maximum and rounds only for display.

| Allowance | Hard limit | 99% deadline $r$ | Max probability of missing $r$ | Max probability of missing $r-1$ |
| --------: | ---------: | ---------------: | -----------------------------: | -------------------------------: |
|         0 |         39 |               12 |                        0.8628% |                          1.7616% |
|         1 |         20 |                8 |                        0.5649% |                          2.5750% |
|         2 |         13 |                6 |                        0.9816% |                         18.7604% |
|         3 |         10 |                6 |                        0.0281% |                          1.1703% |

**Proof by counting.** For fixed allowance and deadline $r$, let
$C_m(w,z,b)$ count ordered panels with $w$ wins, $z$ ties and $b$
losses that need more than $r$ adaptive rounds. Sum the frequencies
above $r$ in the round distribution. A uniform ordered panel is the
first $m$ positions of a uniformly shuffled population. Append one symbol
at a time until length $N$, without changing the purchase plan. For
$n=w+z+b>m$, partition words by their last symbol.

$$
C_n(w,z,b)=C_{n-1}(w-1,z,b)+C_{n-1}(w,z-1,b)+C_{n-1}(w,z,b-1).
$$

Set entries with negative counts to zero. Divide $C_N$ by
$\binom Nw\binom{N-w}z$ to get the exact miss probability for each population.
Maximize the ratios by integer comparison. The reported $r$ passes the
1% limit and $r-1$ fails it. At allowance two, for example, 286 wins,
32 ties and 194 losses attain the 0.9816% maximum.

[`Words.population`](../formal/SameVerdict/Counting/Words.lean) proves the
suffix recurrence. [`Cutoff.draw_deadline`](../formal/SameVerdict/Counting/Blocks.lean)
identifies the resulting ratio with the probability that the
[path price](theory.md#the-price-of-a-deadline) exceeds the allowance.
[`Decision.sample_minimax`](../formal/SameVerdict/Counting/Population.lean)
shows why choosing different IDs cannot reduce the worst miss probability
over assignments of a fixed population to those IDs.

**For a six-round deadline**, allowance one fails even at seven rounds.
Allowance two succeeds at six. Monotonicity makes two the minimum for
99% coverage. The [worst-case guarantee](theory.md#from-a-single-word-to-a-worst-case-guarantee)
requires six extra labels.

## What the randomization buys

| Claim                                                     | Required randomization                                                         |
| --------------------------------------------------------- | ------------------------------------------------------------------------------ |
| Full-panel verdict, serial spending cap and hard deadline | None                                                                           |
| Test size and power                                       | Uniform subset of the frozen population. Order within the subset is arbitrary. |
| Conditional round distribution at a fixed histogram       | Uniform placement of those votes                                               |
| Population miss probabilities above                       | Uniform ordered sample                                                         |

`Plan.compare` uses a uniform sample in selection order. Preserve that
order for the round calculations. Sorting by uncertainty or price may
change the law of votes at each position. Choosing the population or
tuning the rule after seeing labels can invalidate even the test.
Reordering a fixed uniform subset preserves the verdict, size and power.

Within a committed request the answers can be reordered freely. Only
the histogram of that block affects later requests. More generally, a
scheduler reproduces the same round law if at every reachable history
its next **block counts** have the same conditional distribution as
sampling without replacement. Induct over requests, using the count
recurrence above. This condition on the sampler cannot be inferred
from one realized order.

### How much ordering bias can a deadline tolerate?

Suppose the sampler still chooses the **same distribution of subsets**,
but the order within each may change. Let $P$ be the reference law on
ordered draws. Consider all laws $Q$ that preserve those subset
probabilities and satisfy $d_{\rm TV}(P,Q)=\max_B|P(B)-Q(B)|\le\varepsilon$.
For a miss event $A$, let $A^\star$ contain every draw whose subset
has **at least one** order in $A$. Then

$$
\boxed{\max_Q Q(A)=\min\{P(A)+\varepsilon,\ P(A^\star)\}.}
$$

The first bound is the definition of total variation. The second holds
because $A\subseteq A^\star$ and $Q(A^\star)=P(A^\star)$. To attain
the smaller bound, move probability mass from
$A^\star\setminus A$ to missed orders of the same subsets. Move the
same fraction of each source until a total of
$\min(\varepsilon,P(A^\star)-P(A))$ has moved. No event changes by
more than that much, and the miss probability increases by exactly
that much. If there is no mass to move, keep $P$.

[`Reorder.worst`](../formal/SameVerdict/Counting/Reorder.lean) works for
any finite distribution, event and grouping of outcomes. This is a
[total variation calculation](references.md#sampling-and-concentration)
with a fixed marginal. The worst ordering may depend on the labels.
It bounds sensitivity to bias without predicting the effect of a
specific sorting heuristic.

We can compute both terms from the same counts. For $P(A)$ use the
number of late orders of each panel histogram. For $P(A^\star)$ use
**all** orders of that histogram if any are late, zero otherwise.
[`Reorder.reachable_sample`](../formal/SameVerdict/Counting/Reorder.lean)
shows why this works even when several IDs carry the same vote.
Weight by [ordered ID assignments](#will-the-challenger-pass-by-the-deadline).
The table uses the population with the largest uniform six-round miss
probability at each allowance.

| Extra labels | Population $(W,Z,L)$ | Uniform miss | Miss possible on the subset | Largest TV radius for 99% coverage |
| -----------: | -------------------- | -----------: | --------------------------: | ---------------------------------: |
|            2 | $(286,32,194)$       |   0.9816274% |                   99.96769% |                         0.0183726% |
|            3 | $(290,29,193)$       |   0.0281156% |                   96.71583% |                         0.9718844% |

These radii are sharp over all populations. The uniform maximum plus
the radius gives 1%, and at each witness $P(A^\star)>1\%$, so any
larger radius permits a violation. One extra label of allowance buys
**over 50 times** as much tolerance for order bias. Values are rounded.
If no bound on the bias is justified, shuffle uniformly or use the
hard deadline.

## Will the challenger pass by the deadline?

Keep $N=512$, $m=64$, zero margin, six rounds and two extra labels.
Suppose the challenger saves at least 64 errors. The smallest probability
of **approval by round six** is **22.7235%** at $(W,Z,L)=(281,14,217)$.
Without the deadline the [minimum power](design.md) is **22.9234%**
at $(282,12,218)$. A timely answer can still be inconclusive.

Let $A$ denote approval and $R$ the round count. If $\Pr(A)\ge\pi$
and $\Pr(R>r)\le\eta$, then $\Pr(A,R\le r)\ge\pi-\eta$. Here this
gives only about 21.94%. Multiplying the marginal probabilities would
assume independence.

For the exact answer let $D_r(a,z,b)$ count length-$m$ vote words with
$a$ wins, $z$ ties and $b$ losses that approve by round $r$. Each word
can be filled by choosing and ordering distinct IDs within each sign.
Write $(n)_j=n!/(n-j)!$, taken as zero when $j>n$. Then

$$
\Pr(A,R\le r)=
\frac{\sum_{a+z+b=m}D_r(a,z,b)(W)_a(Z)_z(L)_b}{(N)_m}.
$$

The denominator counts ordered samples of distinct IDs. Equivalently,
each such sample extends to $(N-m)!$ population permutations.
[`Panel.draws_eq`](../formal/SameVerdict/Counting/Draw.lean) proves this
identity for any nonnegative integer score on the sampled word.
[`Cutoff.timely_count`](../formal/SameVerdict/Sign/Timely.lean) takes the
indicator of approval and an on-time response.

Timely approval need not be monotone under an improvement to one vote.
For example, reverse wins and losses and complement the verdict in the
[seven-vote example](finite-rounds.md#a-finite-bound-with-ties-or-other-alphabets).
Both panels now approve. Replacing the only loss by a win drops the
four-round success probability from one to $5/7$.

We can still avoid counting every alternative. Among approving
histograms let $\beta$ be the smallest fraction of orders that finish
on time. For every population,

$$
\Pr(A,R\le r)\ge\beta\,\Pr(A).
$$

To see this, group the sum by histogram. Each approving histogram has
$\binom ma\binom{m-a}z$ orders, of which at least a fraction $\beta$
succeed. Multiply by the number of ID assignments per order and sum.
This is [`Cutoff.coverage_le`](../formal/SameVerdict/Sign/Timely.lean).
It needs no independence between the verdict and round count.

Here $\beta$ is about 96.0656%. The
[calculation](../benchmarks/power.py) counts joint successes on the
gain boundaries 64 and 65. At gains of 66 or more, ordinary power is
at least 23.9645% by the [boundary comparison](design.md#one-sum-for-size-and-power).
Multiplying by $\beta$ gives at least 23.02%, above the minimum already
found. All comparisons use exact counts.

When the alternatives have no ties, [one population suffices](design.md#which-budget-buys-timely-approval)
for the entire deadline calculation. The same counter can discard panel
histograms that exceed the available counts of any sign.

For the same test and spending cap, no choice of IDs improves the
[worst-case chance of timely approval](query-order.md#when-the-panel-is-sampled).
If a run misses its deadline, continue until the verdict is forced.
Treating a timeout as retention defines a different decision with
different power.

## External study proposal

The results above come entirely from counting. Two settings could test
how the schedules perform on real predictions and paired scores.

- [OpenML-CC18](https://docs.openml.org/benchmark/) gives a range of
  classification tasks. Compare two frozen classifiers on a common
  split using whole-batch 0–1 loss.
- [WMT22 MQM](https://github.com/google-research/mt-metrics-eval/blob/main/mt_metrics_eval/meta_info.py)
  supplies paired translation scores. Freeze system pairs, score direction
  and joint availability before reveal. Buy both scores per segment.
  Compare the numbers of segment wins and losses, allowing ties.
  The verdict makes no claim about mean translation quality.

**Before reveal.** Register the revision, data provenance and licenses,
split, training recipe, predictions, eligibility, direction of improvement,
sampling frame and order law, margin, target gain, power, calibration,
cutoff table, prices and schedules. State the unit of
purchase, repetitions, uncertainty summaries and how tasks will be
weighted. Keep signed protocols and [archived studies](../README.md#earlier-studies)
separate from exploratory analyses.

**After reveal.** Replay each receipt against trusted inputs and source
values. Compare schedules on identical draws. Any discrepancy with a
known full-panel verdict invalidates the run. Report paired differences
in rounds and cost, tail quantiles and cases with no savings. Separate
the registered random order from any stress test using source order,
blocks or a ranking computed before labeling. Where a census is
available, report whole-batch outcomes and both directions of decision
error. Disclose exclusions, unavailable labels, unaffordable
censuses and any selection using paid labels. Treat repeated orders as
replicates within a task. Historical replay measures hypothetical costs.

This plan draws on [Registered Reports](https://www.cos.io/initiatives/registered-reports)
and the [NeurIPS checklist](https://neurips.cc/public/guides/PaperChecklist).
