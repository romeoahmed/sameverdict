# KnowWhen

KnowWhen is a CPU-only study of selective classification. It asks three questions:

- **Ranking.** Can errors on nearby labeled examples identify which predictions to accept?
- **Batch repair.** At a fixed accepted count, can labeled pairs certify that a proposed exchange reduces errors?
- **Label allocation.** Would the same purchased labels reduce accepted errors if used to retrain the classifier?

## Try it

Install [uv](https://docs.astral.sh/uv/getting-started/installation/) and use the
locked Python 3.15 environment from the repository root:

```sh
uv sync --locked
uv run knowwhen run --datasets digits --models logistic --seeds 0 --output runs/example
uv run knowwhen report runs/example --output runs/example-report
```

Read `runs/example-report/README.md`. Digits is bundled with scikit-learn;
Covertype and UCI datasets download on first use. Reports audit their inputs.
Use `uv run knowwhen audit runs/example` for verification alone. Every run and
report needs a fresh destination; interrupted runs do not resume automatically.

For a small finite-batch experiment:

```sh
uv run knowwhen repair --datasets digits --models logistic --seeds 90 \
  --audit-repetitions 10 --output runs/repair-example
uv run knowwhen report runs/repair-example --output runs/repair-example-report
```

To compare selection with retraining on the same purchased labels:

```sh
uv run knowwhen budget --dataset digits --total 256 --history-fraction 0.5 --output runs/budget-example
uv run knowwhen audit runs/budget-example
```

Each model's accepted and full-batch error counts are in
`runs/budget-example/summary.json`.
[Full study and audit commands](docs/reproducibility.md#budget-allocation-and-offline-retraining)

## Findings

Residual correction adds the nearby average of observed error minus uncertainty
back to the query's uncertainty. It uses Train-fitted geometry, labeled Reference
examples, and Validation-selected strength and neighborhood size.

| Original ranking study | Maximum-probability AURC | Residual AURC |
| ---------------------- | -----------------------: | ------------: |
| Covertype / logistic   |                  0.16767 |       0.14964 |
| Covertype / MLP        |                  0.12691 |       0.12137 |
| Digits / logistic      |                  0.00291 |       0.00566 |

AURC (area under the risk–coverage curve) averages the error rate over nonempty
ranked prefixes. Lower values indicate better ordering. On Spambase, blending
local errors with the original uncertainty outperformed residual correction on
all ten logistic-regression splits. Variance shrinkage improved eight of 14
dataset/model means and worsened six. [Ranking paper](docs/paper.md)

For fixed-batch repair at 80% acceptance on MAGIC/logistic, the exact paired
test used 172.2 labels on average versus 195.0 for the conditional binomial
test. On HTRU2/logistic, both used all 180.2 replacement labels on average.
Each sampled pair costs two labels. These costs exclude fitting and selection.
[Repair results](docs/results/repair.md)

The label-allocation study compared a fixed selector with retraining on the
same purchased labels. In 21 of 22 development conditions, Validation chose
the original ranking. In the remaining condition (MAGIC, split 9200), the
proposed exchange would have removed six accepted errors. The audit spent
64 labels and retained the baseline. In a follow-up on five further MAGIC splits,
a 56-pair cap allowed two exchanges to proceed, removing six and four errors.
On the local-noise control, the unrestricted audit passed early on two splits
and removed 18 more errors than the capped exchange on each.
[Label-budget results](docs/results/budget.md) · [Exchange-size comparison](docs/research-direction.md#12-can-the-audit-afford-the-proposed-exchange)

## Study records

| Study                                                               | Design                                                                                      | Evidence                                                                                                               |
| ------------------------------------------------------------------- | ------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------- |
| Original ranking, 100 fits                                          | [Protocol](docs/protocol.md)                                                                | [Ranking table](docs/results/ranking.md)                                                                               |
| Ranking extension, 140 fits including the original 100 combinations | [Protocol](docs/extension-protocol.md)                                                      | [Ranking table](docs/results/ranking.md) and [diagnostics](docs/results/diagnostics.md)                                |
| Oracle approximation to conditional error                           | [Derivation](docs/research-direction.md#4-oracle-approximation-and-finite-sample-shrinkage) | [Numerical illustration](docs/results/projection.png)                                                                  |
| Fixed-batch repair, 210 development fits and 90 on new datasets     | [Protocol](docs/repair-protocol.md) and [proof](docs/repair-theory.md)                      | [Findings and comparator analysis](docs/results/repair.md)                                                             |
| Label allocation, 22 development conditions                         | [Protocol](docs/budget-protocol.md)                                                         | [Results](docs/results/budget.md) and [interpretation](docs/research-direction.md#11-budgeted-use-of-reference-labels) |
| Exchange size, 20 paired comparisons                                | [Protocol](docs/budget-protocol.md#exchange-size-at-a-fixed-audit-budget)                   | [Audit costs and accepted errors](docs/research-direction.md#12-can-the-audit-afford-the-proposed-exchange)            |

Split standard deviations describe variation across overlapping partitions.
Repair audit repetitions vary the sampled pairs on a fixed fitted batch.

The [research record](docs/research-direction.md) documents decisions made after
seeing results. The [citation audit](docs/references.md) identifies the published
methods and their adaptations. To regenerate raw predictions or check a saved
study, follow [Reproducibility](docs/reproducibility.md). For code changes, see
[Development](docs/development.md) and [Architecture](docs/architecture.md).
