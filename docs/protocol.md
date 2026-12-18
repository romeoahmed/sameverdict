# Measuring rounds and labels

[Overview](../README.md) · [Proofs](theory.md) · [Evaluator](../benchmarks/)

## Reproduce the mathematical benchmark

```sh
uv run --locked python -m benchmarks --csv runs/benchmark.csv
```

The [evaluator](../benchmarks/__main__.py) counts outcomes without
data downloads or random draws. Omit `--csv` for the summary alone.
The CSV contains exact fractional means and integer round quantiles
for each panel histogram and allowance.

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
endpoints. See [`ByCounts.merge` and `Words.dispatch_sum`](../formal/SameVerdict/Counting/Benchmark.lean).

### Reading the results

For a 512–511 majority the exact mean number of votes purchased at zero
allowance is $512\cdot1024/513$. The [fixed schedule](rounds.md#fixed-checkpoints-and-a-counterexample)
takes that many rounds minus 511. The adaptive mean is 11.60 rounds
and the 99th percentile is 17. The worst order still takes 512 rounds.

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

A negative count contributes zero. Divide $C_N$ by
$\binom Nw\binom{N-w}z$ to get the exact miss probability for each population.
Maximize the ratios by integer comparison. The reported $r$ passes the
1% limit and $r-1$ fails it. At allowance two, for example, 286 wins,
32 ties and 194 losses attain the 0.9816% maximum.

[`Words.population`](../formal/SameVerdict/Counting/Words.lean) proves the
suffix recurrence. [`Cutoff.draw_deadline`](../formal/SameVerdict/Counting/Benchmark.lean)
identifies the resulting ratio with the probability that the
[path price](theory.md#the-price-of-a-deadline) exceeds the allowance.
[`Decision.sample_minimax`](../formal/SameVerdict/Counting/Population.lean)
shows why choosing different IDs cannot reduce the worst miss probability
over assignments of a fixed population to those IDs.

**For a six-round deadline**, allowance one fails even at seven rounds.
Allowance two succeeds at six. Monotonicity makes two the minimum for
99% coverage. The [worst-case guarantee](theory.md#from-a-single-word-to-a-worst-case-guarantee)
requires six extra labels.

The 1% limit concerns **lateness**. The test level $1/20$ concerns
**false approval**. If a run misses the deadline, keep the test and
allowance fixed and request further rounds until the verdict is forced.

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
sampling law, cutoff table, prices and schedules. State the unit of
purchase, repetitions, uncertainty summaries and how tasks will be
weighted. Keep signed protocols and [archived studies](../README.md#earlier-studies)
separate from exploratory analyses.

**After reveal.** Replay each receipt against trusted inputs and source
values. Compare schedules on identical draws. Any discrepancy with a
known full-panel verdict invalidates the run. Report paired differences
in rounds and cost, tail quantiles and cases with no savings. Where a
census is available, report whole-batch outcomes and both directions of
decision error. Disclose exclusions, unavailable labels, unaffordable
censuses and any selection using paid labels. Treat repeated orders as
replicates within a task. Historical replay measures hypothetical costs.

This plan draws on [Registered Reports](https://www.cos.io/initiatives/registered-reports)
and the [NeurIPS checklist](https://neurips.cc/public/guides/PaperChecklist).
