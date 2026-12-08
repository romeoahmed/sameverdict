# Geographic holdout on Covertype

A model switch changed direction across wilderness areas. Replacing MLP by
histogram boosting added 57 and 44 accepted errors in Neota, yet removed
76 and 60 in Cache la Poudre. Of the six audit designs, the single terminal
test approved the most genuine improvements under the registered budgets.
All six retained the baseline on every harmful primary trial.
[Protocol](protocol.md) · [Per-rank decisions and costs](results/covertype-decisions.csv)

## Screen and batch effects

We retained all 581,012 feature rows after deduplication. Source fitting used
16,000 rows and local selector calibration used 2,000 other rows from areas
1 and 3. Four batches from areas 2 and 4 each contained 768 rows; each
policy accepted 614. The protocol and executable were frozen at `cc17463`.
At `0977640`, before decoding any target outcome, all 20 candidates and
60 random ranks were sealed. Of 80 candidate–budget cells, 48 met the mixed,
over-budget criterion. Among those, 24 had an unaffordable singleton census.
Another 16 cells allowed a full mixed census and 16 belonged to one-stratum
selector comparisons. Every screened cell was evaluated.
[Label-blind screen](results/covertype-screen.csv) · [Sealed ranks](results/covertype-ranks.json)

The table gives the change in accepted errors avoided by switching. Parentheses
show singleton and exchange gains from the completed difference census.
Reverse model switches have exactly the opposite total. The full table records
the accepted error count of each model and selector.

| Target batch | LR to HG | MLP to HG | LR to LOCAL |
| --- | ---: | ---: | ---: |
| Neota 1 | −54 (−17, −37) | −57 (−14, −43) | +2 (0, +2) |
| Neota 2 | −40 (−19, −21) | −44 (−13, −31) | +5 (0, +5) |
| Cache la Poudre 1 | −19 (−7, −12) | +76 (+61, +15) | −1 (0, −1) |
| Cache la Poudre 2 | −13 (−12, −1) | +60 (+43, +17) | −1 (0, −1) |

In Cache la Poudre the shared prediction changes accounted for most of the
benefit of replacing the MLP. A certificate confined to acceptance exchanges
would target only 15 and 17 of the 76 and 60 errors avoided there.
LR to HG increased errors in all four batches. The source-fitted local
selector changed risk only through exchanges and had smaller effects of
both signs. These are observed differences on the four batches. The data
supply two held-out geographic environments. [Blackard (1998), Covertype, UCI Machine Learning Repository](https://archive.ics.uci.edu/dataset/31/covertype)

## Decisions under a binding label budget

Each affordable budget below census defines another decision about the same
fixed candidate. There are eight positive and eight negative candidates,
three eligible budgets each and three rank repetitions. This gives 72
opportunities per sign per method. Each positive opportunity has the same
weight. The counts below are realized approvals among the 72 positive trials;
the two regime columns each have denominator 36. Mean labels include all
144 trials. Net and missed corrections are sums over repeated decisions.
They cannot be interpreted as corrections to that many distinct forest cells.

| Method | Approved | $s>B$ | $s\le B$ | Harmful switches / 72 | Mean labels | Net corrections | Missed corrections |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Scheduled with final look | 46 | 18 | 28 | 0 | 137.47 | 2,534 | 733 |
| Terminal only | 50 | 18 | 32 | 0 | 148.88 | 2,648 | 619 |
| Fixed-stratum terminal | 31 | 3 | 28 | 0 | 149.33 | 1,598 | 1,669 |
| Symmetric, variance allocation | 25 | 4 | 21 | 0 | 132.60 | 1,433 | 1,834 |
| Directional, variance allocation | 25 | 0 | 25 | 0 | 134.73 | 1,356 | 1,911 |
| Directional, information allocation | 24 | 0 | 24 | 0 | 135.68 | 1,291 | 1,976 |

With $s>B$, the scheduled and terminal columns use exactly the same two-price
pooled endpoint. Across both regimes, every improving trial approved by
directional–variance also passed the terminal test on its registered design.
Another 25 passed only at terminal. Its higher realized yield cost 14.15
more labels per trial on average. The two anytime tests with variance
allocation tied on approval count but exchanged four successes in each
direction. Those successes had different gain sizes. At the same directional
test, information allocation gained one approval and lost two against
variance on matched trials. The mathematical power gain in the 16-pair
example did not yield a general improvement in these deployments.

Conditional on being a positive primary trial, terminal approval counts at
budgets 64, 128 and 256 were 11, 18 and 21 out of 24, respectively.
Directional–variance had 0, 7 and 18. At budget 512 every mixed policy
difference could be censused (296–414 labels); every method made the exact
decision and spent 347.25 labels on average. The four selectors had census
costs 92–100. None were approved at 64 labels. At 128, 256 and 512 all six
designs censused them, adopting the two beneficial selectors and declining the
two harmful ones. Unconditional retention realized zero corrections;
unconditional switching realized the signed gain on each row at zero audit
cost. Pairing each cross-model update with its reverse forces their aggregate
unconditional gain to zero by design.

**Within-batch variation.** For HG to LR on Neota 1 at budget 128, the
information allocator's three decisions were approve, retain and approve,
using 110, 128 and 72 labels. The batch gain stayed at +54. Of 24 beneficial
candidate–budget cells, the three ranks disagreed in six cells for the
terminal test and in three for directional–variance. The paired counts
summarize audit randomization. The geographic sign reversals above describe
variation across batches. Neither rank repeats nor reverse comparisons supply
additional independent environments. Zero observed false approvals is an
empirical outcome; finite-batch validity follows from the sampling design
and the tests proved in the [theory](theory.md).

## Reproduction

Use the committed lockfile and fresh output directories. The compressed
archive digest is checked before either stage. The screen checks regenerated
accepted maps against the digest in the published rank manifest. The commands
below reproduced the map, screen, decisions and purchase records byte for byte
on the study machine (macOS arm64, Python 3.15.2, NumPy 2.5.5, scikit-learn
1.9.1). The evaluation itself uses the standard library.

```sh
mkdir -p data
curl -fL https://archive.ics.uci.edu/ml/machine-learning-databases/covtype/covtype.data.gz -o data/covtype.data.gz
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
uv run --locked --group experiments python -m experiments.covertype screen \
  --ranks docs/results/covertype-ranks.json --out runs/reproduced-screen
cmp runs/reproduced-screen/screen.csv docs/results/covertype-screen.csv
uv run --locked python -m experiments.covertype evaluate \
  --plan runs/reproduced-screen --ranks docs/results/covertype-ranks.json \
  --out runs/reproduced-audit
cmp runs/reproduced-audit/decisions.csv docs/results/covertype-decisions.csv
```

To replay the exact deployed maps without refitting on another numerical
platform, use the archived maps as the plan:

```sh
mkdir -p runs/sealed-screen
gzip -dc docs/results/covertype-maps.json.gz > runs/sealed-screen/maps.json
uv run --locked python -m experiments.covertype evaluate \
  --plan runs/sealed-screen --ranks docs/results/covertype-ranks.json \
  --out runs/sealed-replay
cmp runs/sealed-replay/decisions.csv docs/results/covertype-decisions.csv
```

The evaluator checks the frozen IDs, matching, predictions and equality of the
direct and decomposed risk contrasts. For each of 1,440 budgeted transcripts,
it independently reconstructs the next purchase and verifies the ordered
source labels, budget, first eligible stopping decision and outcome. The
160 unconditional rows are deterministic controls. Repeated training,
screening and evaluation produced identical individual purchase records.
