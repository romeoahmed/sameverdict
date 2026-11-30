# Selection or retraining at the same accepted count

Across five overlapping development splits, the fixed selector averaged 0.6
fewer accepted errors on Digits and 1.2 fewer on MAGIC than retraining on the
same 112 history labels. Those are **pre-audit** differences. On MAGIC the
only proposed replacement set failed to certify, and the final fixed policy and
history refit both averaged 343.8 accepted errors. The audit retained the
baseline in all 22 conditions.

## Primary allocation

Every arm received 112 history and 32 Validation labels. On each split every
policy accepted 216 of 270 Deployment samples on Digits or 2,268 of 2,836 on
MAGIC. The two refits added either the 112 history rows or all 144 purchased
rows to Train. Positive differences in the table favor the history refit.
Seed 9100 is the original split. The sensitivity means use the other five seeds.

| Dataset | Split | Fixed baseline errors | Fixed selected errors | History retrain errors | All 144 retrain errors | Selected minus history retrain | Actual final errors | Audit labels |
| ------- | ----: | --------------------: | --------------------: | ---------------------: | ---------------------: | -----------------------------: | ------------------: | -----------: |
| digits  |  9100 |                     1 |                     1 |                      2 |                      3 |                             -1 |                   1 |            0 |
| digits  |  9200 |                     0 |                     0 |                      1 |                      1 |                             -1 |                   0 |            0 |
| digits  |  9210 |                     2 |                     2 |                      2 |                      2 |                              0 |                   2 |            0 |
| digits  |  9220 |                     0 |                     0 |                      0 |                      0 |                              0 |                   0 |            0 |
| digits  |  9230 |                     0 |                     0 |                      0 |                      0 |                              0 |                   0 |            0 |
| digits  |  9240 |                     0 |                     0 |                      2 |                      2 |                             -2 |                   0 |            0 |
| magic   |  9100 |                   329 |                   329 |                    328 |                    329 |                              1 |                 329 |            0 |
| magic   |  9200 |                   347 |                   341 |                    349 |                    349 |                             -8 |                 347 |           64 |
| magic   |  9210 |                   376 |                   376 |                    376 |                    376 |                              0 |                 376 |            0 |
| magic   |  9220 |                   309 |                   309 |                    308 |                    308 |                              1 |                 309 |            0 |
| magic   |  9230 |                   355 |                   355 |                    354 |                    354 |                              1 |                 355 |            0 |
| magic   |  9240 |                   332 |                   332 |                    332 |                    332 |                              0 |                 332 |            0 |

Before audit, selected minus history-refit errors ranged from −2 to 0 on Digits
and −8 to +1 on MAGIC. Dividing by the accepted count gives mean risk
differences of −0.278 and −0.053 percentage points, respectively. These
overlapping splits measure sensitivity to partition and purchase order.

All 12 allocation conditions on split 9100 selected maximum probability.
Across the full grid and sensitivity series, maximum probability tied for
the fewest errors on the 25 accepted Validation rows in 19 conditions, won
outright twice and lost once. The frozen order resolves ties in its favor.
At the primary allocation on split 9100, retraining reduced Digits full-batch
errors from 12 to 11 while increasing accepted errors from 1 to 2. On MAGIC
it reduced accepted errors from 329 to 328 with 568 full-batch errors in both arms.

## The 162-pair proposal on MAGIC

On MAGIC split 9200 the blend proposed replacing 162 accepted samples. Full
evaluation gave 347 accepted errors for the baseline, 341 for the proposal
and 349 for the history refit. The audit checked after 8, 16 and 32 pairs.
By the last look, six pairs favored adoption and nine favored retention. The next
look required 128 labels, exceeding the 112-label audit budget. The baseline
therefore kept its 347 errors at a cost of 64 audit labels plus 144 history
and Validation labels. The other 21 conditions bought zero audit labels.

The [complete table](trials.json) gives error counts for every arm. Divide
by `accepted` for accepted risk and by `evaluation_labels` for full-batch risk.
The case name identifies the raw trial. Independent review and evaluation on separately chosen splits remain pending.
[Protocol](../budget-protocol.md) · [Reproduction and replay](../reproducibility.md#budget-allocation-and-offline-retraining)
