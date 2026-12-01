# Selection or retraining with the same labels

Development protocol `knowwhen-budget-v1-dev`, 2026-11-30.
The retraining comparison was specified after the ranking and repair studies
and before these budget trials. [Research record](research-direction.md#11-budgeted-use-of-reference-labels)

## Comparison

On the same Deployment batch, how many accepted predictions are wrong when
purchased labels are used to select a policy or retrain the classifier?
All policies accept the same number of samples. Their accepted IDs and
predicted classes can differ.

| Policy            | Fitting and selection                                                                         | Deployment ranking                                |
| ----------------- | --------------------------------------------------------------------------------------------- | ------------------------------------------------- |
| Fixed baseline    | Fit standardized logistic regression on Train                                                 | Descending maximum class probability              |
| Fixed selector    | Keep the baseline classifier. Use purchased history and Validation labels to choose a ranking | Selected ranking                                  |
| History refit     | Refit the scaler and logistic regression on Train plus the purchased history                  | Descending maximum class probability of the refit |
| Full-packet refit | Refit both on Train plus the purchased history and Validation rows                            | Descending maximum class probability of the refit |

The primary contrast is the fixed selector's accepted errors **before audit**
minus the history refit's accepted errors. The secondary contrast uses the
full-packet refit. Positive differences favor retraining. Divide by the
common accepted count for the paired risk difference. Also report each
model's full-batch errors and the fixed policy's actual post-audit outcome.
The paired certificate applies only to a fixed classifier. A refit can change
correctness even on IDs accepted by both models. [Certificate proof](repair-theory.md)

## Samples and label costs

Split Digits and feature-deduplicated MAGIC into stratified Train, Reference,
Validation and Deployment partitions (50%, 20%, 15%, 15%). Draw history and
Validation prefixes in label-blind random order. All arms receive the same
purchased packet. For total budget $B$ and history fraction $f$, reserve 32
labels for Validation, buy $H=\lfloor f(B-32)\rfloor$ history labels, and leave
$B-32-H$ for the Deployment audit. Charge each arm $H+32$ labels even if it
uses only history. A standalone maximum-probability baseline requires zero
extra labels. Train labels are common to all arms and excluded from this
budget. The saved refit IDs identify the Train rows followed by the purchased
rows. After the audit decision, evaluate on the entire Deployment batch.

Use identical Deployment IDs and tie keys across arms. For a partition of
size $n$, accept $\max(1,\lfloor 0.8n\rfloor)$ samples, resolving score ties
by ascending key. Evaluate three rankings on Validation in this order.

1. Maximum class probability, highest first.
2. Mean fixed-model error among the ten nearest purchased history samples, lowest first.
3. An equal-weight average of local error and model uncertainty (one minus maximum probability), lowest first.

Compute squared Euclidean distances after Train-fitted standardization and
unwhitened PCA retaining 95% of the variance. Break equal-distance ties by history purchase order. Choose the
first ranking with the fewest accepted Validation errors, then apply it to
Deployment.

## Fixed-model audit

Freeze both acceptance sets. Within each set difference, sort the IDs by
ascending proposal score and then tie key. Pair the two ordered lists and
sample whole pairs uniformly without replacement. Each purchase reveals both
true labels and costs two. Identical sets cost zero.

Cap looks of 8, 16, 32, 64, 128, 256 and 512 pairs at the population size and
remove duplicates. For a nonempty population with $L$ distinct looks, use
$0.05/(2L)$ at each look, counting all looks before applying the budget.
Adopt at the first passing look. At a census, adopt exactly when outgoing
errors exceed incoming errors. Otherwise retain the baseline when the next
look is unaffordable or the schedule ends.

## Development conditions

On split 9100, cross both datasets with budgets of 128 and 256 and history
fractions of 0.25, 0.50 and 0.75. The six allocations per dataset share one
Train fit. At 256/0.50,
run five further splits per dataset (9200, 9210, 9220, 9230, 9240). For split
seed $s$, use $s+1$ for pool order, $s+2$ for tie keys and $s+3$ for pair order.

Report split 9100 separately from the five sensitivity splits. Retain every
condition. The overlapping splits describe sensitivity to the partition and
purchased samples. [Development results](results/budget.md) · [Interpretation](research-direction.md#11-budgeted-use-of-reference-labels)

## Exchange size at a fixed audit budget

Exploratory follow-up `knowwhen-exchange-size-v1`, 2026-12-01. Two sets of
$q$ accepted items among $n$ examples can exchange at most $\min(q,n-q)$
pairs. With 32 Validation labels and 80% acceptance, $q=25$. A quarter-count
cap permits six pairs and an unrestricted exchange at most seven. At 90%
acceptance, $q=28$ and even an unrestricted exchange has at most four pairs.
These small Validation sets offer little resolution for choosing an exchange
size. Set the Deployment cap from the available audit labels.

Compare unrestricted exchange with a cap of 56 pairs, the most that 112 audit
labels can cover. Both arms share the classifier, 112 history labels, 32
Validation labels, selected ranking and 80% acceptance. Freeze both proposals
before querying either arm. For the capped proposal retain the highest-scored
removals and lowest-scored entrants, then pair in ascending score and tie-key
order. Each arm draws from its own pair population under the fixed-model audit
above, with a separate label allowance and the same random seed.

Cross Digits, MAGIC and the matched local- and uniform-noise controls with
split seeds 9300, 9310, 9320, 9330 and 9340. The primary contrast is capped
minus unrestricted accepted errors after audit, within each split. Report
pre-audit errors, actual audit costs, stopping reasons and both same-packet
refits alongside it. Include zero-exchange splits. Summarize each dataset
separately. The splits reuse examples and do not give independent replications.
