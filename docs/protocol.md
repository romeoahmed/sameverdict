# Measuring rounds and labels

[Overview](../README.md) · [Proofs](theory.md) · [Evaluator](../benchmarks/)

## Reproduce the mathematical benchmark

```sh
uv run --locked python -m benchmarks --csv runs/benchmark.csv
```

The command needs no dataset or random seed. It prints the results below
and writes 4,304 panel profiles with exact fractional means and integer
round quantiles. Omit `--csv` for the summary alone.
The tables are synthetic. Lean proves the [counting identities](../formal/README.md#wins-ties-and-losses).
Python evaluates them. The [external study](#external-study-proposal)
is a draft.

Compare serial purchase, fixed checkpoints and adaptive batches on the
**same order**, with one label per unit and no capacity limit. At zero
allowance all three stop at the same position. At allowance three each
schedule may spend up to three additional labels. Buying the full panel
always costs $m$ labels and one round for these cases.

| Panel                                                       | What varies                                        | What to inspect                         |
| ----------------------------------------------------------- | -------------------------------------------------- | --------------------------------------- |
| Majority won by one vote                                    | $m+1$ doubles from 16 to 1,024                     | Rounds when almost every vote is needed |
| [Sign test](sign-test.md) at $N=512$, $m=64$, $\alpha=1/20$ | All 2,145 possible counts of wins, ties and losses | How ties affect the cost of waiting     |

### Counting orders without simulating them

A histogram fixes the counts, leaving every placement equally likely.
Only the evaluator knows those counts. At each feedback boundary, group
prefixes by the counts seen so far and rounds spent. Store their number
and total labels. For a block of $j$ items add one round and $j$ labels
to each prefix. Multiply each contribution by

$$
\binom ju\binom{j-u}v
$$

for an increment of $u$ wins, $v$ ties and $j-u-v$ losses. After a
decision, append unread symbols one at a time at zero cost **in the
evaluator only**. Every word reaches its final histogram exactly once.
Recover the mean labels and the entire round distribution by dividing
by the number of words. For majority, discard branches that cannot reach
the target counts. The same recurrence handles both studies.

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

The counts have no assumed relative frequency. For example, on 64 ties
with allowance three, adaptive buys 63 labels in five rounds. Fixed
checkpoints buy 61 in nine. The choice saves four waits at the cost of
two labels. The terminal verdict in both cases is to retain.

## Pricing a deadline

**A sample composition and a population composition answer different
questions.** Conditional on any of the 2,145 panel histograms, zero
allowance gives at least 99% probability of finishing within 14 rounds.
Before drawing the panel, the sharp uniform deadline is **12 rounds**.
Even the most difficult population cannot always draw its slowest panels.

For the same sign test, the [deadline calculation](../benchmarks/deadlines.py)
covers all $\binom{514}{2}=131{,}841$ possible population histograms.
The table includes two intermediate allowances to locate the smallest
price that meets a six-round target. The probabilities are rounded.
Each column maximizes separately over populations.

| Allowance | Hard limit | 99% deadline $r$ | Max probability of missing $r$ | Max probability of missing $r-1$ |
| --------: | ---------: | ---------------: | -----------------------------: | -------------------------------: |
|         0 |         39 |               12 |                        0.8628% |                          1.7616% |
|         1 |         20 |                8 |                        0.5649% |                          2.5750% |
|         2 |         13 |                6 |                        0.9816% |                         18.7604% |
|         3 |         10 |                6 |                        0.0281% |                          1.1703% |

**Proof by counting.** For a fixed deadline $r$, let $C_m(w,z,b)$ count
the panel words with these counts needing more than $r$ adaptive rounds.
Read it from the round distribution above. A uniform ordered panel is the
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
suffix recurrence. [`Cutoff.draw_deadline`](../formal/SameVerdict/Counting/Population.lean)
identifies the resulting ratio with the probability that the
[path price](theory.md#the-price-of-a-deadline) exceeds the allowance.
At allowance one, even seven rounds miss the target. At two, six rounds
suffice. Monotonicity in both arguments makes two the minimum.

These are scheduling probabilities under the stated draw. The statistical
test still has level $1/20$. A missed deadline calls for more rounds,
never an early verdict. Both allowances and quantiles are synthetic
design calculations. No target labels were used.

## External study proposal

No external run is registered or scored here. Start with two contrasting
families. Treat each comparison as a separate fixed batch.

- **[OpenML-CC18](https://docs.openml.org/benchmark/).** Compare logistic
  regression with a random forest on each classification task at official
  repeat 0, fold 0. Use whole-batch 0–1 loss. This local single-split study
  measures variation across tasks.
- **[WMT22 MQM](https://github.com/google-research/mt-metrics-eval/blob/main/mt_metrics_eval/meta_info.py).**
  For en-de, en-ru and zh-en separately, pair adjacent non-reference
  systems in lexical order without reuse. Freeze a joint availability mask
  before reading scores. Buy both scores per rated segment. Count which
  system wins more often, allowing ties. Disclose exclusions. This target
  differs from mean translation quality.

Possible extensions are [ImageNet Testbed](https://github.com/modestyachts/imagenet-testbed)
for distribution shift, [MASSIVE 1.1](https://huggingface.co/datasets/AmazonScience/massive)
for multilingual intent classification and [CivilComments-WILDS](https://github.com/p-lambda/wilds/blob/main/wilds/datasets/civilcomments_dataset.py)
as a binary control. Register each before accessing target outcomes.
Keep historical ACS and UCI results separate.

**Before reveal.** Record the revision, source hashes and licenses, split,
ordered IDs, training-only recipes, prediction maps, direction of improvement,
eligibility, prices, sampling procedure and cutoff table. Freeze one direction
per comparison. Propose $\alpha=1/20$, $m=\min(N,64)$, sensitivity limits
32 and 128, and allowances of zero and three whole units. Convert units to
prices explicitly. A two-score unit costs two labels. Specify repetitions
and uncertainty summaries before registration.

**After reveal.** Check source answers and replay each order through the
first eligible stop. Any verdict mismatch with the full panel invalidates
the run. Keep individual purchase records private. Report paired differences
in rounds and cost, tail quantiles, no-saving cases, losses, errors and
both directions of decision error when the census is available. Disclose
unavailable data and unaffordable censuses. Report per-task results and
equal-task means within families. Multiple orders of a batch remain one
task. Replaying historical scores measures hypothetical purchases.

This plan draws on [Registered Reports](https://www.cos.io/initiatives/registered-reports)
and the [NeurIPS checklist](https://neurips.cc/public/guides/PaperChecklist).
