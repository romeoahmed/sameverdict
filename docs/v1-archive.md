# Ranking, repair and retraining archive

The tag `v1-studies` preserves the ranking, repair and retraining code,
protocols, manuscript and results. To reproduce them from a clean checkout:

```sh
git checkout v1-studies
uv sync --locked
```

Follow `docs/reproducibility.md` **in that checkout** for the study commands and
MAGIC case extraction.

- **Ranking.** The study evaluated 140 dataset, model and split combinations. Residual correction improved Covertype ranking and worsened
  Digits/logistic. On Spambase/logistic blending won on all ten splits.
- **Repair.** Across 210 development fits and 90 fits on new datasets, the
  paired test certified exchanges at fixed acceptance. At 80% acceptance on
  MAGIC/logistic it spent 172.2 audit labels on average versus 195.0 for the
  conditional binomial test. Both exhausted the replacement census on
  HTRU2/logistic. Audit repetitions reuse fitted batches.
- **Allocation.** All 22 development conditions retained the baseline after
  audit. In the later 20 paired exchange-size comparisons, a 56-pair cap made
  two MAGIC improvements affordable. On two local-noise splits the unrestricted
  exchange corrected 18 additional errors at the same audit cost.
- **Retrospective cross-model recount.** Each baseline was compared separately with
  the history and full-packet refits. Across 44 development contrasts, 9 improved,
  20 tied and 15 worsened. Across 40 exchange-study contrasts, the counts were
  8, 24 and 8. No shared accepted ID changed predicted class in any contrast.
  Each difference census would have cost 2–16 deployment labels. These are
  overlapping retrospective contrasts and hypothetical census costs.

To reproduce the recount, generate **both** budget studies in the tagged
checkout. Align the rows of `predictions.npz` by `deployment_ids` and
reconstruct the baseline mask from `plan.json`'s `baseline_ids`. For each refit use its
own accepted mask and argmax class predictions. Count shared accepted IDs with
different classes plus the size of the symmetric difference for the census
cost. Sum old minus new errors on these IDs using source labels, and compare
with the corresponding accepted-error difference in `summary.json`.
