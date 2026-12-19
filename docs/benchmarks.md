# Measuring rounds and labels

[Overview](../README.md) · [Test design](power.md) · [Scheduling](scheduling.md) · [Evaluator](../benchmarks/)

The [empirical study](experiments.md) fixes observed populations. Here
we ask what can happen on **any** population. Use the default
[sign test](sign-test.md) on 64 of 512 disagreements at level 5% and
zero margin. At unit prices, unlimited capacity and zero extra spending,
three different guarantees give three deadlines.

| What must the deadline cover?                        | Rounds needed |
| ---------------------------------------------------- | ------------: |
| Every possible input in every order                  |            39 |
| At least 99% of shuffles of each panel tally         |            14 |
| At least 99% of ordered samples from each population |            12 |

The [calculation](#pricing-a-deadline) also prices a tighter deadline.
For a review that must finish within six rounds, the [order sensitivity](#how-much-ordering-bias-can-a-deadline-tolerate)
shows how easily the 99% guarantee can be lost.

## Reproduce the mathematical benchmark

```sh
uv run --locked python -W error -m benchmarks --csv runs/benchmark.csv
```

The [evaluator](../benchmarks/__main__.py) counts outcomes without
downloads or random draws. The optional CSV gives exact means and
round quantiles by panel histogram and allowance. To check only
[power](power.md) or the [finite tail bound](finite-rounds.md), run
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

The [counter](../benchmarks/counting.py) stops each path at the first
decisive answer, even when a paid batch reaches farther. The dispatcher
knows only completed replies. The evaluator can look **inside** a batch
to locate the serial stop without changing the next request.

At length $t$ a state records wins $a$, ties $z$, the round count $r$
and the paid endpoint $j$. Losses equal $t-a-z$. Let $g$ be the smaller
[remaining quota](sign-test.md#how-two-gaps-determine-the-next-request).

1. If $g=0$, record $(T,R,J,V)$, the stop, rounds, units bought and verdict.
2. If $t=j$ and the prefix is open, issue the next request, replacing
   $j$ by its endpoint and increasing $r$ by one.
3. Advance by $k=\min(g,j-t)$. No intermediate answer can decide the
   verdict or trigger a new request. For each increment of $w$ wins and
   $u$ ties, multiply the incoming count by
   $\binom{k}{w}\binom{k-w}{u}$ and add it to the new state.

Each vote word follows exactly one path. A common suffix has the same
effect on histories merged at a state. The [block identities](../formal/SameVerdict/Counting/Blocks.lean)
justify grouping orders by counts. At a stop $s=a+z+b$ with $b$ losses,
three uses of the same counts require different weights.

- **Fixed panel histogram.** Append the unread $m-s$ votes in one step.
  Multiply by the multinomial count of their remaining signs. Divide
  by the number of orderings of the whole histogram.
- **Fixed population.** For a uniform ordered sample from $(W,Z,L)$,
  each stopped prefix represents
  $(W)_a(Z)_z(L)_b(N-s)_{m-s}$ draws. The first three factors assign
  distinct IDs to the signs. The last fills the remaining panel in
  any order. Divide by $(N)_m$, with $(n)_j$ the falling factorial.
- **Given a serial entry.** When the record fixes the prefix histogram,
  the ID and suffix factors cancel under [exchangeable order](serial-logs.md#when-the-log-determines-a-probability).
  Normalize the compatible prefix counts directly.

The entire last request is paid for in all three calculations.

### A shortcut for serial and fixed schedules

For a given population it takes just two [ordinary approval sums](power.md#one-sum-for-size-and-power)
per prefix length to get the entire serial stopping law. At length $t$
put $u=m-t$. On row $h$ use the [two cutoff tables](../benchmarks/power.py)
$\min(h+1,c_{h+u})$ and $\max(0,c_{h+u}-u)$.
The first fills the unread slots with losses, the second with wins.
Let $f_t$ and $a_t$ be their approval probabilities on the first $t$
draws. The first event implies the second.

The serial reviewer is still working exactly when these completions
disagree. Thus by [`Cutoff.pending_iff`](../formal/SameVerdict/Sign/Capacity.lean),

$$
p_t=\Pr(T>t)=a_t-f_t,\qquad \mathbb E[T]=\sum_{t=0}^{m-1} p_t.
$$

For fixed checkpoints $0=s_0<s_1<\cdots<s_j=m$, request $i+1$
is issued exactly when $T>s_i$. Consequently

$$
\mathbb E[R_{\rm fixed}]=\sum_{i<j}p_{s_i},\qquad
\mathbb E[L_{\rm fixed}]=\sum_{i<j}(s_{i+1}-s_i)p_{s_i}.
$$

Here $L$ counts purchased units. For a constant test both costs are
zero. At round $r$ the fixed late probability is $p_{s_r}$ and the
timely approval probability is $f_{s_r}$, extending the checkpoints
by $m$ after exhaustion. The [capacity ceiling](power.md#can-a-larger-allowance-overcome-limited-capacity)
is $f_{\min(m,B_r)}$.

Here $B_r$ is the cumulative capacity through round $r$.
The two sums give an independent check on the prefix counts.
For vote cutoffs let $u_i$ be the [fastest endpoints](serial-logs.md#when-only-the-stop-is-known).
With both sequences held at $m$ after exhaustion, summing the sharp
tail bounds gives

$$
\sum_{i\ge0}p_{u_i}\ \le\ \mathbb E[R_{\rm greedy}]
\ \le\ \sum_{i\ge0}p_{s_i}.
$$

Both extremes are possible given **only** the serial stopping law.
Uniform ordered sampling adds information. We count paths under that
law to get the actual adaptive mean and round distribution.

If the verdict was also logged, apply the [guaranteed checkpoint](serial-logs.md#two-checkpoints-per-verdict)
separately to approvals and retentions. With $g_i^+$ for approvals
and $g_i^-$ for retentions, the sharp upper bound on the mean becomes

$$
\sum_{i\ge0}(a_{g_i^-}-f_{g_i^+}).
$$

Indeed, $f_t$ is the probability of approval by serial position $t$,
and $1-a_t$ that of retention by $t$. Subtract the two guaranteed
masses from one. The check for a single record needs no population.

```python
from bisect import bisect_left

from benchmarks.deadlines import fastest, guaranteed
from sameverdict import Rule, Schedule

rule = Rule.sign_test(512, 64)
schedule = Schedule((1,) * rule.size)
q = rule.cutoffs[-1]
assert bisect_left((0, *fastest(schedule, rule.minimum)), 60) == 4
assert bisect_left((0, *guaranteed(schedule, q)), 60) == 23
```

### Where the saved rounds come from

On each ordered draw let $F$ and $R$ be the fixed and adaptive round
counts, and $V$ their common verdict. Since $R\le F$, the same saving
can be counted by its size or by the deadlines it changes.

$$
\begin{aligned}
\mathbb E[F-R]&=\sum_{k\ge1}\Pr(F-R\ge k),\\
\mathbb E[(F-R)\mathbf 1\{V=v\}]
&=\sum_{r\ge0}\bigl[\Pr(R\le r,V=v)-\Pr(F\le r,V=v)\bigr].
\end{aligned}
$$

A draw with verdict $v$ contributes once at each deadline from $R$ to
$F-1$. The approval and retention contributions add to the mean saving.
The [report](experiments.md#explore-the-results) divides this sum by
$\mathbb E[F]$ for the relative reduction. Computing the probability
of saving at least $k$ rounds requires the two times **on the same
draw**. The two marginal completion curves alone do not give it.

### Reading the results

For a shuffled 512–511 majority, the last required win appears at
position $512\cdot1024/513$ on average. The [fixed schedule](rates.md#fixed-checkpoints-and-a-counterexample)
saves 511 rounds against serial review. Adaptive review saves almost
another 500 rounds with the same votes.

| Schedule          | Mean votes bought | Mean rounds | Worst rounds |
| ----------------- | ----------------: | ----------: | -----------: |
| One at a time     |          1,022.00 |    1,022.00 |        1,023 |
| Fixed checkpoints |          1,022.00 |      511.00 |          512 |
| Adaptive batches  |          1,022.00 |       11.60 |          512 |
| Whole panel       |          1,023.00 |        1.00 |            1 |

The first three schedules have zero allowance. Buying the whole
panel can exceed the serial bill. The adaptive 99th percentile is 17.
The [lower certificate](finite-rounds.md#finite-checks)
already rules out 16 without counting the entire round distribution.
By [binary tail monotonicity](finite-rounds.md#the-exact-worst-binary-tallies),
these are the largest adaptive mean and 99th percentile over every
tally of 1,023 binary votes. The worst order still takes 512 rounds.
For example, start with 511 wins, follow with 511 losses and end with
a win. After the first request the approval gap stays at one until the last win.

At zero allowance the highest adaptive mean over sign-test histograms is
$26941/2928\approx9.2012$ rounds at 4 wins, 60 ties and 0 losses. Every
fixed population under uniform panel sampling mixes these conditional
means, so its expected rounds are below 9.202. A particular order can
still require [39 rounds](scheduling.md#one-word-makes-every-checkpoint-tight).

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
[path price](scheduling.md#the-price-of-a-deadline) exceeds the allowance.
[`Decision.sample_minimax`](../formal/SameVerdict/Counting/Population.lean)
shows why choosing different IDs cannot reduce the worst miss probability
over assignments of a fixed population to those IDs.

**For a six-round deadline**, allowance one fails even at seven rounds.
Allowance two succeeds at six. Monotonicity makes two the minimum for
99% coverage. The [worst-case guarantee](scheduling.md#from-a-single-word-to-a-worst-case-guarantee)
requires six extra labels.

## What the randomization buys

| Claim                                                     | Required randomization                                                        |
| --------------------------------------------------------- | ----------------------------------------------------------------------------- |
| Full-panel verdict, serial spending cap and hard deadline | None                                                                          |
| Test size and power                                       | Uniform subset of the fixed population. Order within the subset is arbitrary. |
| Conditional round distribution at a fixed histogram       | Uniform placement of those votes                                              |
| Population miss probabilities above                       | Uniform ordered sample                                                        |

`Plan.compare` uses a uniform sample in selection order. Preserve that
order for the round calculations. Sorting by uncertainty or price may
change the law of votes at each position. Choosing the population or
tuning the rule after seeing labels can invalidate even the test.
Reordering a fixed uniform subset preserves the verdict, size and power.

Permuting answers within a committed request preserves the round count
and bill, since only the block histogram affects future requests. It
can change where a serial reviewer would have stopped inside the block.
More generally, a scheduler reproduces the same round law if at every
reachable history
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
Without the deadline the [minimum power](power.md) is **22.9234%**
at $(282,12,218)$. A timely verdict can retain the incumbent.

Let $A$ denote approval and $R$ the round count. If $\Pr(A)\ge\pi$
and $\Pr(R>r)\le\eta$, then $\Pr(A,R\le r)\ge\pi-\eta$. Here this
gives only about 21.94%. Multiplying the marginal probabilities would
assume independence.

For the exact answer let $D_r(a,z,b)$ count length-$m$ vote words with
$a$ wins, $z$ ties and $b$ losses that approve by round $r$. Each word
can be filled by choosing and ordering distinct IDs within each sign.
Using $(n)_j=0$ when $j>n$ gives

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
at least 23.9645% by the [boundary comparison](power.md#one-sum-for-size-and-power).
Multiplying by $\beta$ gives at least 23.02%, above the minimum already
found. All comparisons use exact counts.

When the alternatives have no ties, [one population suffices](power.md#which-budget-buys-timely-approval)
for the entire deadline calculation. The same counter can discard panel
histograms that exceed the available counts of any sign.

For the same test and spending cap, no choice of IDs improves the
[worst-case chance of timely approval](query-order.md#when-the-panel-is-sampled).
If a run misses its deadline, continue until the verdict is forced.
Treating a timeout as retention defines a different decision with
different power.

The [empirical study](experiments.md) applies the same counter to fixed
classification, translation and preference data.
