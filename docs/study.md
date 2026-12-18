# How many rounds does feedback save at the same label cost?

[Scheduling](theory.md) · [Exact counts](protocol.md) · [Study code](../benchmarks/study/)

This is a retrospective comparison on fixed data. The primary outcome
is **mean fixed rounds minus mean adaptive rounds** with no extra labels
and unlimited capacity. Both schedules buy exactly the serial prefix on
each order. The gain cannot be negative. Its size and how often it is
zero are the empirical questions.

## Run one track

**Before scoring**, freeze one signed Git revision of this protocol,
the source lists and code. Keep a dated copy in the team record and
disclose prior access to outcomes. This is an internal
[preregistration](https://www.cos.io/initiatives/prereg) on existing data.
The signature alone does not establish when the design was shared.

Use [uv](https://docs.astral.sh/uv/) and a clean Git checkout. Check
that `git rev-parse HEAD` matches the shared revision and `git status --short`
is empty. Review source terms before downloading. From the repository
root, run **only your row**. No Lean setup or other track is required.
[uv adds the training dependencies](https://docs.astral.sh/uv/concepts/projects/run/)
only to the two OpenML commands.

| Track                     | Command                                                                                                        |
| ------------------------- | -------------------------------------------------------------------------------------------------------------- |
| Binary classification     | `uv run --locked --with-requirements benchmarks/study/cc18.txt python -W error -m benchmarks.study binary`     |
| Multiclass classification | `uv run --locked --with-requirements benchmarks/study/cc18.txt python -W error -m benchmarks.study multiclass` |
| Translation in 2022       | `uv run --locked python -W error -m benchmarks.study wmt22`                                                    |
| Translation in 2023       | `uv run --locked python -W error -m benchmarks.study wmt23`                                                    |

- Downloads are cached under `data/`. Each WMT run reads the same
  [MTME archive](https://data.statmt.org/wmt26/mt-metrics-eval-v2.tgz)
  (about 0.9 GB). An existing `data/mtme.tgz` works without extraction.
- Retry a failed download with the same command. If a source remains
  inaccessible before scoring, record the reason in
  `data/<track>.unavailable.json`, for example `{"43":"HTTP 404 after retry"}`
  or `{"en-de":"score file absent"}`. Rerun without substituting a source.
  Report checksum, alignment, fit or replay failures for review. Keep
  the original record of any failure after scoring.
- After `Verified`, check the source list, exclusions, pair names and
  eligible counts. Send **only** `runs/<track>.json`
  through the agreed channel, noting any deviations. Preserve the original.
  Keep `data/` private, including predictions and individual receipts.

## What is fixed

[Each comparison](../benchmarks/study/sources.py) has an ordered list
of eligible units and a local reader. The code builds the whole track
before scoring. Public files already contain outcomes, so this separation
is procedural. Let $(W,Z,L)$ count wins, ties and losses among the $N$
eligible units. The [conditional sign test](sign-test.md) uses margin zero,
level $1/20$ and $m=\min(64,N)$ units. This common budget carries no
[power guarantee](design.md) for these populations.

### Classification

These [OpenML-CC18](https://www.openml.org/search?type=benchmark&id=99)
tasks have complete numeric predictors. The selection and single fold
support paired comparisons, with no [suite ranking](https://docs.openml.org/benchmark/).

- `binary` uses 43 spambase, 3917 kc1, 9952 phoneme, 9957 qsar-biodeg,
  10093 banknote-authentication and 146820 wilt.
- `multiclass` uses 6 letter, 28 optdigits, 2074 satimage, 9960 wall-robot-navigation,
  9985 first-order-theorem-proving and 14969 GesturePhaseSegmentationProcessed.

Use the [task split](https://docs.openml.org/concepts/tasks/), repeat 0,
fold 0, in original row order. Fit [standardized logistic regression](https://scikit-learn.org/stable/common_pitfalls.html)
and a random forest on training rows only. The [recipe](../benchmarks/study/cc18.py)
fixes the forest seed and model settings. No tuning. Buy one label per
disagreement. A forest win saves one error and a loss adds one. Both may
be wrong in multiclass tasks. Report $(W-L)$ divided by **all test rows**
and the disagreement fraction separately. Keep identical predictions
as zero-cost retentions.

### Translation

Use segment MQM for [WMT22](https://aclanthology.org/2022.wmt-1.2/)
(en-de, en-ru, zh-en) and [WMT23](https://aclanthology.org/2023.wmt-1.51/)
(en-de, he-en, zh-en). Follow the [MTME reader](https://github.com/google-research/mt-metrics-eval/blob/68a481aea1a787392d55af8f76ac8ef40c5f4664/mt_metrics_eval/data.py)
for `human-scores/<direction>.mqm.seg.score`.

1. Remove references and [listed outliers](https://github.com/google-research/mt-metrics-eval/blob/68a481aea1a787392d55af8f76ac8ef40c5f4664/mt_metrics_eval/meta_info.py).
   Sort scored system names in Python string order. Pair neighbors without
   reuse, incumbent first. Record any unpaired name.
2. Index positions **within each system before dropping `None`**. Keep
   jointly rated segments. Retain pairs with no overlap in the handoff
   and omit them from estimates.
3. Charge two scores together. Higher [converted MQM](https://github.com/google-research/mt-metrics-eval/blob/68a481aea1a787392d55af8f76ac8ef40c5f4664/mt_metrics_eval/converters/score_mqm.py)
   wins. Preserve ties. Report $(W-L)/N$ as net segment preference.
   Shared documents and [selection of rated segments](https://aclanthology.org/2023.findings-acl.826/)
   limit generalization to document quality or unrated text.

## Recompute and review

Verify authorship, dates and the design signature. Place the track
files in `runs/` and recompute the tables on the frozen revision.

```sh
uv run --locked python -W error -m benchmarks.study report
```

- `cases.csv` gives [exact estimates](protocol.md#counting-orders-without-simulating-them)
  under uniform ordered sampling without replacement from each $(W,Z,L)$.
  Cross unlimited or eight units per round with zero or three extra
  units per run. Three pairs cost six scores. Subtract adaptive cost
  from fixed cost and keep negative label savings. The full panel is a
  cost reference that may exceed the allowance.
- Report means, 99th percentiles and the probability of missing round six.
  `rounds_floor` uses only the [serial stopping law](theory.md#what-if-we-already-have-a-log-of-serial-stops).
  `timely_bound` is the sharp upper bound on approval by six given only
  the joint law of serial stops and verdicts.
  [Separate capacity and allowance losses](design.md#a-fixed-test).
  Late runs continue. False approval applies when $W\le L$, false retention
  when $W>L$.
- `summary.csv` weights tasks equally within each classification track.
  Average pairs within direction, then directions equally within each year.
  Show case variation, census panels and zero gains. Label missing sources
  and handoffs as partial. Report each track separately. Differences
  cannot isolate the effect of ties or a time trend. Exact counting
  removes simulation error. The selected cases support neither a pooled
  test nor a population-wide interval.

The [local replay](../benchmarks/study/replay.py) checks the verdict, bill
and receipts on a `Random(0)` sample and the same subset in source order.
The two observed round counts are diagnostics. Aggregates cannot verify
them or the input alignment. Independently reproduce the first
evaluable case in each track, following the source and pairing order
above. Check input hashes, reconstruct positions and signs from the
sources, then compare counts and charges.
Record discrepancies and sign the reviewed results together.
Report costs in labels and rounds. Historical replay cannot establish
production time or monetary savings.
