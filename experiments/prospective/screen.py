"""Run the v0.3 feature screen. No target-label reader is part of this experiment."""

import os
import warnings
from collections.abc import Sequence
from fractions import Fraction
from itertools import batched
from pathlib import Path
from typing import TYPE_CHECKING

from .artifacts import Record, save, write_rows

if TYPE_CHECKING:
    from sklearn.compose import ColumnTransformer
    from sklearn.ensemble import RandomForestClassifier
    from sklearn.linear_model import LogisticRegression
    from sklearn.preprocessing import StandardScaler

from knowwhen import freeze, freeze_chow

from .inputs import (
    ID,
    SOURCE_STATES,
    STATES,
    Cohort,
    acs_cohort,
    gas_cohorts,
)

BUDGETS = (32, 64, 128)
PAIRS = (("LR80", "RF80"), ("LR65", "RF85"), ("RF65", "RF85"))
ASYMMETRIC = ((0, Fraction(1, 3)), (1, 0))
THREADS = ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS")
type Transform = ColumnTransformer | StandardScaler
type Models = dict[str, LogisticRegression | RandomForestClassifier]


def fit(dataset: str, sources: list[Cohort]) -> tuple[Transform, Models]:
    """Fit the source-only transformation and both registered classifiers."""
    import numpy as np
    from sklearn.compose import ColumnTransformer
    from sklearn.ensemble import RandomForestClassifier
    from sklearn.linear_model import LogisticRegression
    from sklearn.preprocessing import OneHotEncoder, StandardScaler

    acs = dataset == "acs2018"
    rows = [features for source in sources for features in source.rows.values()]
    labels = [source.labels[i] for source in sources for i in source.rows]
    # Give all categories the same representation, including the missing category.
    transform = (
        ColumnTransformer(
            [
                ("continuous", StandardScaler(), [0, 7]),
                (
                    "categorical",
                    OneHotEncoder(handle_unknown="ignore"),
                    [1, 2, 3, 4, 5, 6, 8, 9],
                ),
            ]
        )
        if acs
        else StandardScaler()
    )
    models: Models = {
        "LR": LogisticRegression(C=1, solver="lbfgs", max_iter=2000),
        "RF": RandomForestClassifier(
            n_estimators=128,
            min_samples_leaf=5,
            max_features="sqrt",
            random_state=17,
            n_jobs=1,
        ),
    }
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        x = transform.fit_transform(np.asarray(rows, dtype=str if acs else float))
        for name, model in models.items():
            try:
                model.fit(x, labels)
            except (ValueError, Warning) as error:
                raise RuntimeError(f"{dataset} {name} fit failed: {error}") from error
    return transform, models


def diag_counts(sizes: tuple[int, int, int]) -> list[int]:
    """Implement the supplementary eight-label allocation using exact ratio ties."""
    counts = [int(n > 0) for n in sizes]
    for _ in range(8 - sum(counts)):
        h = max(
            (i for i, n in enumerate(sizes) if counts[i] < n),
            key=lambda i: Fraction(sizes[i], counts[i] + 1),
        )
        counts[h] += 1
    return counts


def candidates(
    dataset: str,
    target: str | int,
    block: int,
    n: int,
    policies: dict[str, dict[int, int]],
    scores: dict[str, dict[int, float]],
) -> tuple[list[Record], list[Record]]:
    """Freeze directional supports and every eligibility cell."""
    summaries, designs = [], []
    for lhs, rhs in PAIRS:
        equal = lhs == "LR80"
        for old, new in ((lhs, rhs), (rhs, lhs)):
            a, b = policies[old], policies[new]
            binary = dataset == "acs2018"
            losses = ("0-1", "income") if binary and not equal else ("0-1",)
            for loss in losses:
                diff = freeze_chow(
                    a,
                    b,
                    binary=binary,
                    reject_cost=Fraction(1, 2) if equal else Fraction(1, 4),
                    loss=ASYMMETRIC if loss == "income" else None,
                )
                sizes = (
                    sum(u.old is not None and u.new is not None for u in diff.units),
                    len(a.keys() - b.keys()),
                    len(b.keys() - a.keys()),
                )
                diagnostic = loss == "0-1" and 8 < len(diff) <= 24
                row = {
                    "dataset": dataset,
                    "target": target,
                    "block": block,
                    "old": old,
                    "new": new,
                    "loss": loss,
                    "n": n,
                    "q_old": len(a),
                    "q_new": len(b),
                    "S": sizes[0],
                    "O": sizes[1],
                    "I": sizes[2],
                    "N": len(diff),
                    "null_cap": str(diff.null_total),
                    "two_point": int(diff.endpoints_only),
                }
                for budget in BUDGETS:
                    if not len(diff):
                        status = "identical"
                    elif len(diff) <= budget:
                        status = "affordable"
                    elif equal and not all(sizes):
                        status = "one-stratum"
                    else:
                        status = "primary"
                    row[f"B{budget}"] = status
                row["diag8"] = int(diagnostic)
                design = {
                    "old": old,
                    "new": new,
                    "loss": loss,
                    "cap": str(diff.null_total),
                    "two_point": diff.endpoints_only,
                    "units": [
                        [u.id, str(u.width), [str(v - u.support[0]) for v in u.support]]
                        for u in diff.units
                    ],
                    "diag_counts": diag_counts(sizes) if diagnostic else None,
                }
                if equal:
                    for matching, by in (
                        ("id", None),
                        ("difficulty", (scores[old[:2]], scores[new[:2]])),
                    ):
                        paired = freeze(a, b, binary=binary, match_by=by)
                        design[matching] = [[u.old_id, u.new_id] for u in paired.pairs]
                summaries.append(row)
                designs.append(design)
    return summaries, designs


def screen_batch(
    out: Path,
    dataset: str,
    target: str | int,
    block: int,
    cohort: Cohort,
    ids: Sequence[ID],
    transform: Transform,
    models: Models,
) -> list[Record]:
    """Rank source-fitted predictions and freeze every candidate on one batch."""
    import numpy as np

    ids = sorted(ids)
    x = transform.transform(
        np.asarray(
            [cohort.rows[i] for i in ids], dtype=str if dataset == "acs2018" else float
        )
    )
    n = len(ids)
    policies, predictions, difficulties = {}, {}, {}
    for name, model in models.items():
        probabilities = model.predict_proba(x)
        classes = model.classes_[np.argmax(probabilities, axis=1)].tolist()
        confidence = probabilities.max(axis=1).tolist()
        predictions[name] = {"class": classes, "score": confidence}
        difficulties[name] = {i: 1 - p for i, p in enumerate(confidence)}
        order = sorted(range(n), key=lambda i: (-confidence[i], i))
        for pct in (65, 80) if name == "LR" else (65, 80, 85):
            q = n * pct // 100
            chosen = sorted(order[:q])
            policies[f"{name}{pct}"] = {i: classes[i] for i in chosen}
    tag = f"{dataset}-{target}-{block}.json"
    save(
        out / "plans" / tag,
        {
            "ids": ids,
            "predictions": predictions,
            "accepted": {k: list(v) for k, v in policies.items()},
        },
    )
    summaries, designs = candidates(dataset, target, block, n, policies, difficulties)
    save(out / "designs" / tag, designs)
    return summaries


def screen(data: Path, output: Path) -> None:
    """Rebuild the plans, designs and eligibility table from target features."""
    for name in THREADS:
        if os.environ.get(name) != "1":
            raise ValueError(f"Set {name}=1 before starting Python.")
    output.mkdir(parents=True, exist_ok=False)
    (output / "plans").mkdir()
    (output / "designs").mkdir()
    summary = []
    for dataset in ("acs2018", "uci224"):
        cohorts: dict[str | int, Cohort] = {}
        if dataset == "acs2018":
            cohorts.update((state, acs_cohort(data, state)) for state in STATES)
            source_ids = set(SOURCE_STATES)
        else:
            cohorts.update(gas_cohorts(data))
            source_ids = set(range(1, 6))
        transform, models = fit(
            dataset, [c for t, c in cohorts.items() if t in source_ids]
        )
        for target, cohort in cohorts.items():
            if target in source_ids:
                continue
            for number, batch in enumerate(batched(cohort.rows, 512, strict=False)):
                if len(batch) >= 128:
                    summary.extend(
                        screen_batch(
                            output,
                            dataset,
                            target,
                            number,
                            cohort,
                            batch,
                            transform,
                            models,
                        )
                    )
    write_rows(output / "screen.csv", summary)
