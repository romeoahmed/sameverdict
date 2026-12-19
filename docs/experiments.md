# How many rounds can the same labels save?

[Offline report](#explore-the-results) · [Study design](#populations-and-costs) · [Exact counting](benchmarks.md#counting-orders-without-simulating-them) · [Code](../study/)

Each time a reviewer sends a request, the next decision must wait for
the reply. How many of those waits can we remove while paying for
exactly the same answers?

We replayed 158 model comparisons across classification, translation
and human preferences. At a panel limit of 64, the seven group means
ranged from **4.53 to 22.50 fewer rounds**. A round is one request
and its reply. The study measures neither elapsed time nor how people
would respond to a different batch.

## What changes on a single draw?

Draw eligible units uniformly without replacement and keep their order.
Fix a [one-sided sign test](sign-test.md) at the 5% level with zero
margin. Use the whole eligible population if it fits in the panel.
Compare two schedules on **that same ordered panel**.

- **Fixed checkpoints** start with the shortest prefix that could
  decide the test, then request one more unit at a time. These are the
  [largest safe fixed requests](scheduling.md#from-a-single-word-to-a-worst-case-guarantee)
  at zero allowance and unlimited capacity.
- **Adaptive batches** use every reply to recompute the shortest
  continuation that could decide the test. All units up to that point
  can be bought together.

Both stop on the same unit and return the full panel verdict. The
difference in rounds on that draw is the saving, including zero.
We count all possible ordered draws from each recorded population
[exactly](benchmarks.md#counting-orders-without-simulating-them).
The randomness comes from the proposed review design. We do not
reconstruct the chronological order of the original evaluations.

## Results at a panel budget of 64

Each task, translation direction or Arena archive gets equal weight
within its group, shared equally among its included pairs. A census
means all eligible units fit in the panel. The review can still stop
early. The last three columns are means per draw. All reported figures are
rounded independently.

| Group                            | Pairs | Census | Fixed rounds | Adaptive rounds | Rounds saved |
| -------------------------------- | ----: | -----: | -----------: | --------------: | -----------: |
| Binary classification            |     6 |      5 |         7.65 |            3.12 |     **4.53** |
| Multiclass classification        |     6 |      2 |        16.71 |            3.32 |    **13.40** |
| WMT22                            |    18 |      0 |        28.74 |            6.24 |    **22.50** |
| WMT23                            |    19 |      0 |        24.88 |            5.25 |    **19.63** |
| Arena preferences                |    95 |      0 |        26.86 |            5.74 |    **21.12** |
| Large binary, logistic to forest |     7 |      1 |        23.78 |            5.01 |    **18.78** |
| Large binary, forest to boosting |     7 |      2 |        23.92 |            5.48 |    **18.44** |

**Where do the savings come from?** On Arena, both schedules buy
52.43 votes on average. Of the 21.12 rounds saved per draw, 6.04
come from approving the challenger and **15.08 from retaining the
incumbent**. Each [contribution](benchmarks.md#where-the-saved-rounds-come-from)
includes the probability of that verdict.

**Does a faster decision imply a better challenger?** The two large
binary comparisons use the same seven test splits. They save almost
the same number of rounds. Yet the forest improves on logistic
regression by 2.94 percentage points in mean accuracy and wins approval
on 48.78% of draws. Boosting trails the forest by 0.28 points and
wins approval on 12.09%. These approval rates mix different underlying
gains. To plan a test for a specified gain, use the [power analysis](power.md).

### Which decisions arrive by round six?

On Arena, **22.40%** of draws eventually approve the challenger.
Three different questions use that same set of draws.

| By round six                   |   Fixed | Adaptive | Denominator        |
| ------------------------------ | ------: | -------: | ------------------ |
| Reached either verdict         | 0.0456% |   71.95% | All draws          |
| Approved the challenger        |      0% |   17.47% | All draws          |
| Delivered an eventual approval |      0% |   77.98% | Draws that approve |

Fixed review first matches adaptive round-six approval at **round 37**.
That 31-round difference compares two points on the approval curves.
The mean saving of 21.12 compares both schedules **on each draw**.

To find when a share $p$ of eventual approvals has arrived, mix the
joint probabilities $A_i(r)=\Pr_i(V=\text{approve},R\le r)$ with the
study weights $w_i$. Take the first $r$ satisfying

$$
\sum_i w_i A_i(r)\ \ge\ p\sum_i w_i A_i(\infty).
$$

Taking $p=90\%$ gives round 7 for adaptive review and round 38 for
fixed review. A group with no approvals has no approval quantiles.

### What can be guaranteed from the log alone?

Now discard the order and the underlying tally. For each comparison,
keep the rule and the joint distribution of the serial stopping position
and verdict. The [log bounds](serial-logs.md#two-checkpoints-per-verdict)
range over every hidden sequence compatible with that information.
They describe ambiguity in the missing answers. A finite sample of
log entries would have additional estimation error.

On Arena, the logs put the mean saving between **2.30 and 23.43 rounds**.
For a specific target, the width of the range depends on the group.

| Chance of saving at least ten rounds | Compatible with logs | Uniform draws |
| ------------------------------------ | -------------------: | ------------: |
| Arena preferences                    |     20.29% to 98.05% |        95.72% |
| Multiclass classification            |     65.27% to 68.28% |        66.92% |

The multiclass logs alone locate this probability within about three
percentage points. The Arena estimate depends much more on what we know about the
order and the tally. Each bound is sharp at the selected threshold. A proposed
**whole curve** must also pass the [interval tests](serial-logs.md#which-completion-curves-are-possible).

On Arena, by round 26 even the slowest compatible adaptive orders
finish **63.15%** of reviews. Fixed checkpoints finish **46.40%**.
That gap gives a lower bound of **16.75 percentage points** on the
[total variation distance](serial-logs.md#how-far-is-a-proposed-law-from-the-log)
between the completion distributions. It is attainable here by putting
each record at its latest compatible round. This measures how much
probability mass must move between rounds. It does not count the
individual reviews that finish earlier.

## What changes under other designs?

**Capacity and spending.** For the original comparisons at budget 64,
limit a request to eight units or leave it unrestricted. Allow zero
or three extra units above the serial stop **over the entire run**.
The table shows approval by round six as a percentage of all Arena draws.

| Units per round | Extra votes |         Fixed |    Adaptive from logs | Adaptive under uniform draws |
| --------------- | ----------: | ------------: | --------------------: | ---------------------------: |
| Unlimited       |           0 |            0% |    0.00664% to 20.29% |                       17.47% |
| Unlimited       |           3 |         1.33% |      10.82% to 22.40% |                       22.40% |
| 8               |           0 |            0% | 2.75 × 10⁻⁶% to 0.66% |                        0.17% |
| 8               |           3 | 1.58 × 10⁻¹⁰% |      0.0254% to 0.66% |                        0.65% |

With unlimited capacity and three extra votes available, even the
lower bound beats fixed review by 9.49 percentage points. Adaptive
review takes 3.44 rounds on average. It buys 54.00 votes against
53.82 for fixed review because the last batch can pass the serial
stop. Timely and eventual approval both round to 22.40% here. About
2.45 draws per million still approve after round six.

With eight slots, six rounds cover at most 48 votes. Even
[removing the spending limit](power.md#a-fixed-test) cannot lift
timely approval above 0.66% under uniform draws. Late reviews continue.

**Panel size.** Recalibrate the test at limits of 16, 32, 64 and 128
for the two smaller classification groups and both WMT years. Mean
savings rise from 2.37 to 50.89 rounds on WMT22. On the six smaller
binary tasks they peak at 4.53 rounds at 64. Five comparisons already
fit a census there. Changing the panel can change the decision rule.

**Direction.** At 64, swap incumbent and challenger in every group,
preserving ties. Reversing forest to boosting changes approval from
12.09% to 46.43%, while mean savings move from 18.44 to 18.28 rounds.
Reversals reuse the same observations. These checks are exploratory.

## Populations and costs

A win favors the challenger. Let $W,Z,L$ count wins, ties and losses
among $N=W+Z+L$ eligible units. At budget $B$ the panel has
$m=\min(B,N)$ units. The three sources give **signed gain** different
interpretations.

- **Classification.** The [OpenML collector](../study/openml.py)
  uses 19 of the [72 OpenML-CC18 tasks](https://www.openml.org/api/v1/json/study/99)
  at [repeat zero, fold zero](https://docs.openml.org/concepts/tasks/).
  Fit imputation, encoding and scaling on training rows only. Compare
  logistic regression with a random forest, then the forest with
  histogram gradient boosting on the seven large binary tasks.
  Each disagreement costs one label. Two wrong predictions give a
  tie. Gain is the change in accuracy. Divide $W-L$ by the total number
  of test rows, including agreements.
- **Translation.** The [WMT collector](../study/wmt.py) uses segment
  MQM scores for three directions each in [WMT22](https://aclanthology.org/2022.wmt-1.2/)
  and [WMT23](https://aclanthology.org/2023.wmt-1.51/). Exclude references
  and [MTME outliers](https://github.com/google-research/mt-metrics-eval/blob/main/mt_metrics_eval/meta_info.py).
  Pair adjacent systems in name order without reuse, incumbent first.
  Align segment positions before removing missing values. Six WMT22
  pairs have no jointly scored segments and stay out of the estimates.
  One unit costs two [published scores](https://github.com/google-research/mt-metrics-eval/blob/main/mt_metrics_eval/converters/score_mqm.py#L87-L96),
  each potentially averaged over raters. Higher scores win. Gain
  $(W-L)/N$ measures net wins per jointly scored segment, ignoring score magnitude.
- **Preferences.** The [Arena collector](../study/arena.py) uses the
  training CSV from [Arena Human Preference 55K](https://huggingface.co/datasets/lmarena-ai/arena-human-preference-55k).
  Keep distinct model pairs with at least 128 battles. The earlier
  name in lexicographic order is the incumbent regardless of screen
  position. Each battle costs one vote. Preserve ties. Gain $(W-L)/N$
  measures net wins per battle.

The results describe these populations. One fold cannot rank models
over a [benchmark suite](https://docs.openml.org/benchmark/). Shared
documents and [segment selection](https://aclanthology.org/2023.findings-acl.826/)
limit generalization. [Arena sampling](https://proceedings.mlr.press/v235/chiang24b.html)
and [unequal exposure](https://arxiv.org/abs/2504.20879) affect which
pairs qualify. Treat each comparison as a separate review. The 5%
level applies to each fixed null population, with no simultaneous
guarantee across model pairs.

## Reproduce

Skip collection if you already have the population tables. If you have
`runs/results.json`, [go straight to the report](#explore-the-results).
Run the commands from the repository root with [uv](https://docs.astral.sh/uv/).

1. **From source data**, check the terms of each dataset and run
   the three independent collectors. Only OpenML trains models.

   ```sh
   uv run --locked --group openml python -W error -m study.openml
   uv run --locked python -W error -m study.wmt
   uv run --locked python -W error -m study.arena
   ```

2. **From the three population tables** in `runs/populations/`, compute
   every summary without training or downloading data.

   ```sh
   uv run --locked python -W error -m study
   ```

   `comparisons.csv` records counts, test parameters and paired timing.
   `schedules.csv` adds bills, percentiles and deadline results under
   resource limits. `results.json` contains group aggregates for the
   report. All three are written under `runs/`. Counts and fractions
   stay exact until export. Use the counts for tiny tails, since
   subtracting rounded probabilities can erase them.

### Explore the results

With **`runs/results.json` alone**, install the report dependencies
and export a self-contained HTML file. The local `data/` and `runs/`
directories are excluded from version control.

```sh
pnpm --dir report install --frozen-lockfile
uv run --locked --group report flask --app report export
```

Open `runs/report.html` offline or preview the same page with
`uv run --locked --group report flask --app report run`. The
[report](../report/) contains group statistics, with no pair IDs,
predictions or individual votes.

Start with Arena preferences at round six. Switch from **Finish** to
**Approve** to see how many decisions favored the challenger. Return
to **Finish** and choose **Largest lead from logs** to inspect round 26. Under **Save**, choose ten rounds to compare the paired saving
with the range allowed by the log. The [capacity view](capacity.md)
prices reservations across all possible inputs for the selected rule.
