# KnowWhen

KnowWhen studies **which predictions a fixed classifier should accept**.
This small, CPU-only Python project examines two questions:

- **Ranking:** can nearby labeled errors improve confidence ordering on held-out
  data?
- **Batch repair:** can a proposed acceptance set reduce errors at the same
  accepted count, and how many labels are needed to certify that improvement?

The classifier's predicted labels never change. Ranking scores are not calibrated
probabilities, and a batch certificate does not cover future inputs.

## Try it

Install [uv](https://docs.astral.sh/uv/getting-started/installation/) and use the
locked Python 3.14 environment from the repository root:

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

## Findings

Residual correction adds the nearby average of observed error minus uncertainty
back to the query's uncertainty. It uses Train-fitted geometry, labeled Reference
examples, and Validation-selected strength and neighborhood size.

| Original ranking study | Maximum-probability AURC | Residual AURC |
| ---------------------- | -----------------------: | ------------: |
| Covertype / logistic   |                  0.16767 |       0.14964 |
| Covertype / MLP        |                  0.12691 |       0.12137 |
| Digits / logistic      |                  0.00291 |       0.00566 |

AURC (area under the risk–coverage curve) averages error rates over ranked
prefixes; lower is better. Convex blending is often competitive with residual
correction or better. Variance shrinkage did not resolve the failure cases. The [paper](docs/paper.md) preserves
these results, their mathematics, and the original/extension distinction.

The later [repair study](docs/repair-results/README.md) measures risk improvement
and annotation cost at equal accepted count. It includes exact finite-population
certification, classical comparators, and negative results for strong predictors.
Its [theory](docs/repair-theory.md) derives a one-tail evaluation of the certificate
and separates finite-population gains from the benefit of conditioning on paired
errors. The findings support conditional benefits, with established statistical
ingredients and no demonstrated universal advantage.

## Read, reproduce, change

| Purpose                                      | Start here                                    |
| -------------------------------------------- | --------------------------------------------- |
| All studies and their evidence               | [Documentation](docs/README.md)               |
| Full commands, artifact layout, verification | [Reproducibility](docs/reproducibility.md)    |
| Hypotheses, failed refinements, chronology   | [Research record](docs/research-direction.md) |
| Source-to-claim and adaptation checks        | [Citation audit](docs/references.md)          |
| Functional boundaries and implementation     | [Architecture](docs/architecture.md)          |
| Environment, checks, repository policy       | [Development](docs/development.md)            |

Repeated splits overlap. Audit randomizations are not additional classifier fits.
Curated JSON/Markdown/PNG evidence is versioned; downloaded data and raw NPZ runs
are local and ignored. A fresh checkout can read the conclusions but must regenerate
raw runs before sample-level auditing.
