# KnowWhen

**When should a classifier trust its own prediction?**

KnowWhen is a small Python research project for an introductory AI course. It
studies **selective classification**: a model predicts a label, then a separate
rule decides whether to accept that prediction or abstain.

The idea is simple: if a classifier makes more mistakes than its confidence
suggests on nearby labeled examples, treat its next prediction in that region
more cautiously. KnowWhen tests when this local evidence helps—and when it hurts.

[Quick start](#quick-start) · [How it works](#how-it-works) ·
[Findings](#what-we-found) · [Reproduce](#reproduce-the-studies) ·
[Paper](docs/paper.md) · [Documentation](docs/README.md)

## Quick start

You need **Python 3.14** and **[uv](https://docs.astral.sh/uv/getting-started/installation/)**.
No GPU is required. From the repository root, install the locked environment and
run one experiment on the bundled handwritten-digit dataset:

```sh
uv sync --locked
uv run knowwhen run --datasets digits --models logistic --seeds 0 --output runs/quickstart
uv run knowwhen audit runs/quickstart
uv run knowwhen report runs/quickstart --output runs/quickstart-report
```

This trains one logistic regression classifier, compares the selectors on the
same held-out data, verifies the saved evidence, and generates a report. Digits
needs no dataset download; the initial environment setup needs network access.

Open `runs/quickstart-report/README.md` to read the results. The output includes:

| File                          | What you get                                                |
| ----------------------------- | ----------------------------------------------------------- |
| `README.md`                   | AURC scores and comparisons with maximum probability        |
| `risk-coverage.png`           | Error rate as more predictions are accepted                 |
| `operating-points.md`         | Outcomes at acceptance thresholds chosen on validation data |
| `summary.json`, `trials.json` | Aggregate results and individual trial records              |

Use a **new run directory and a new report directory** each time. Runs do not
resume automatically, and reports do not overwrite existing directories.
`report` also audits its input before writing; the explicit `audit` command is
useful when you only want to verify a run.

To browse the completed study without installing anything, start with the
[original results](docs/results/README.md) or the
[extension results](docs/extension-results/README.md).

## How it works

A classifier can be confident and wrong. KnowWhen asks whether errors on similar
examples can improve the order in which its predictions are accepted.

1. **Train a classifier.** Fit logistic regression or a small MLP, then freeze it.
2. **Collect local evidence.** On a separate labeled reference set, subtract each
   prediction's reported uncertainty from its observed error (0 or 1).
3. **Adjust uncertainty.** Add the average residual among nearby reference
   examples, multiplied by a correction strength. Choose neighborhood size and
   strength on validation data.
4. **Accept or abstain.** Lower scores are accepted first. Evaluate the resulting
   ordering and the validation-chosen acceptance thresholds on untouched test data.

```text
selection score = model uncertainty + strength × mean nearby residual
```

Model uncertainty is one minus the largest predicted class probability.
Neighbors are found in standardized, PCA-reduced features fitted on training data.
The correction changes which predictions are accepted; the classifier's labels
stay fixed. The resulting score is a ranking signal, not a calibrated error
probability.

Comparators include maximum probability, entropy, probability and logit margins,
temperature scaling, Trust Score, local error rates, and a convex blend of local
error with model uncertainty. The extension adds variance shrinkage,
confidence-only neighbors, and shuffled residuals to investigate why correction
succeeds or fails. See the [paper](docs/paper.md) for the equations and derivations.

## What we found

**Local evidence helps in some settings, but residual correction is not a reliable
improvement everywhere.**

The primary metric is **AURC** (area under the risk–coverage curve): it summarizes
error rates as increasingly many predictions are accepted. Lower is better.
These examples show mean test AURC over ten splits from the
[original study](docs/results/README.md):

| Dataset / classifier            | Maximum probability | Residual correction | Outcome  |
| ------------------------------- | ------------------: | ------------------: | -------- |
| Covertype / logistic regression |             0.16767 |             0.14964 | Improves |
| Covertype / MLP                 |             0.12691 |             0.12137 | Improves |
| Digits / logistic regression    |             0.00291 |             0.00566 | Worsens  |

Convex blending is often competitive or better. In the extension, variance
shrinkage fails to preserve the Covertype gains, and residual correction worsens
both Spambase models while blending improves them. Those negative results are
part of the conclusion; shrinkage remains an experimental comparator.

The original study has **100 trials**: five datasets × two classifiers × ten
splits. The extension has **140 trials**, including the original combinations
and 40 more on Spambase and Banknote. It reuses the original partitions, and the
repeated splits overlap. These results do not establish independent replication,
universal improvement, distribution-shift robustness, or certified risk control.

Read the [full comparison](docs/extension-results/README.md) and
[diagnostics](docs/extension-results/diagnostics.md) for all settings, alternative
metrics, and outcomes at specific acceptance thresholds.

## Reproduce the studies

The quick start checks one trial. The commands below run the complete studies
using the same locked environment. Covertype, Spambase, and Banknote download to
`data/` on first use; synthetic datasets are generated locally.

### Original study: 100 trials

The defaults select Local noise, Uniform noise, Moons, Digits, and Covertype;
both classifiers; and seeds 0–9.

```sh
uv run knowwhen run --output runs/reproduction
uv run knowwhen audit runs/reproduction
uv run knowwhen report runs/reproduction --output runs/reproduction-report
```

### Exploratory extension: 140 trials

`--extended` adds the three exploratory selectors. Name the extra datasets
explicitly to reproduce the complete extension:

```sh
uv run knowwhen run --extended \
  --datasets local_noise uniform_noise moons digits covertype spambase banknote \
  --output runs/extension-repeat
uv run knowwhen audit runs/extension-repeat
uv run knowwhen report runs/extension-repeat --output runs/extension-repeat-report
```

The separate analytical illustration reproduces a population squared-error
identity; it is not another classifier benchmark:

```sh
uv run python scripts/projection_check.py --output runs/projection-check
```

Raw evidence lives under `runs/` and is ignored by Git, along with downloaded
data. The curated reports in `docs/` can be read from a fresh checkout, but
`audit` needs the raw run and its prediction arrays. See the
[reproducibility guide](docs/reproducibility.md) for artifact layout, provenance,
and verification limits, or `uv run knowwhen run --help` for command options.

## Explore the project

| If you want to…                                           | Start here                                                                              |
| --------------------------------------------------------- | --------------------------------------------------------------------------------------- |
| Understand the argument and mathematics                   | [Paper](docs/paper.md)                                                                  |
| Follow hypotheses, failed refinements, and next questions | [Research record](docs/research-direction.md)                                           |
| Check the exact experimental design                       | [Original protocol](docs/protocol.md), [extension protocol](docs/extension-protocol.md) |
| Trace claims to the literature                            | [Citation audit](docs/references.md)                                                    |
| Read or change the implementation                         | [Architecture](docs/architecture.md), [source](src/knowwhen/)                           |
| Run checks or contribute a change                         | [Development guide](docs/development.md), [tests](tests/)                               |

For code changes, run these checks in the locked environment:

```sh
uv run ruff check .
uv run ruff format --check .
uv run ty check --error-on-warning
uv run pytest
```

Keep experimental changes aligned with the protocols and preserve negative
findings. Tests check scientific invariants and evidence integrity; they do not
require a proposed method to outperform a baseline.
