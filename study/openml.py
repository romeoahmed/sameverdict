"""Evaluate fixed OpenML task splits with training-only preprocessing."""

import json
from collections import Counter
from collections.abc import Iterator
from pathlib import Path

import numpy as np
from scipy.io.arff import loadarff
from sklearn import ensemble, impute, linear_model, pipeline, preprocessing

from study import DATA, Comparison
from study.tables import download, save

# Task IDs identify the dataset version, target and official split.
TASKS = {
    "binary": (43, 3917, 9952, 9957, 10093, 146820),
    "multiclass": (6, 28, 2074, 9960, 9985, 14969),
    "large": (219, 3904, 7592, 9977, 14952, 14965, 167120),
}


def load_task(task: int, folder: Path):
    """Read repeat zero, fold zero, preserving original row order within each split."""
    api = "https://www.openml.org/api/v1/json"
    spec = json.loads(download(folder / "task.json", f"{api}/task/{task}").read_bytes())
    inputs = {item["name"]: item for item in spec["task"]["input"]}
    source = inputs["source_data"]["data_set"]
    dataset = source["data_set_id"]
    info = json.loads(
        download(folder / "dataset.json", f"{api}/data/{dataset}").read_bytes()
    )["data_set_description"]
    raw = download(
        folder / "data.arff", info["url"], checksum=("md5", info["md5_checksum"])
    )
    url = inputs["estimation_procedure"]["estimation_procedure"]["data_splits_url"]
    splits = download(folder / "split.arff", url)
    rows, schema = loadarff(raw)
    split, _ = loadarff(splits)
    fold = split[(split["repeat"] == 0) & (split["fold"] == 0)]
    train, test = (
        np.sort(fold["rowid"][fold["type"] == k]) for k in (b"TRAIN", b"TEST")
    )
    if not np.array_equal(np.sort(np.r_[train, test]), np.arange(len(rows))):
        raise ValueError(f"Invalid partition in task {task}.")
    return rows, schema, source["target_feature"], train.astype(int), test.astype(int)


def predict(
    rows, schema, target: str, train, test, *, boosting: bool
) -> dict[str, list[str]]:
    # SciPy reads missing numeric values as NaN and nominal ones as b"?".
    parts = []
    for kind, transform in (
        ("numeric", impute.SimpleImputer(strategy="median")),
        (
            "nominal",
            preprocessing.OneHotEncoder(handle_unknown="ignore", sparse_output=False),
        ),
    ):
        columns = [
            rows[name]
            for name in schema.names()
            if name != target and schema[name][0] == kind
        ]
        if columns:
            x = np.column_stack(columns)
            parts.append(transform.fit(x[train]).transform(x))
    features = np.column_stack(parts)
    models = {
        "logistic": pipeline.make_pipeline(
            preprocessing.StandardScaler(),
            linear_model.LogisticRegression(max_iter=2000),
        ),
        "forest": ensemble.RandomForestClassifier(
            n_estimators=100, n_jobs=1, random_state=0
        ),
    }
    if boosting:
        models["boosting"] = ensemble.HistGradientBoostingClassifier(
            max_iter=100, early_stopping=False, random_state=0
        )
    y = rows[target][train].astype(str)
    return {
        name: model.fit(features[train], y).predict(features[test]).tolist()
        for name, model in models.items()
    }


def score(
    group: str, task: int, predictions: dict[str, list[str]], truth: list[str]
) -> Iterator[Comparison]:
    """Only disagreements need labels. Count both-wrong disagreements as ties."""
    contrasts = [("logistic", "forest")]
    if group == "large":
        contrasts.append(("forest", "boosting"))
    for old, new in contrasts:
        votes = Counter(
            (b == y) - (a == y)
            for a, b, y in zip(predictions[old], predictions[new], truth, strict=True)
            if a != b
        )
        if group != "multiclass" and votes[0]:
            raise ValueError(f"A binary disagreement tied in task {task}.")
        name = f"large_{new}" if group == "large" else group
        yield Comparison(
            name, str(task), old, new, len(truth), votes[1], votes[0], votes[-1]
        )


def comparisons() -> Iterator[Comparison]:
    for group, tasks in TASKS.items():
        for task in tasks:
            print(f"Fitting OpenML task {task}", flush=True)
            folder = DATA / "openml" / str(task)
            rows, schema, target, train, test = load_task(task, folder)
            predictions = predict(
                rows, schema, target, train, test, boosting=group == "large"
            )
            (folder / "predictions.json").write_text(
                json.dumps({"row": test.tolist(), **predictions})
            )
            yield from score(
                group, task, predictions, rows[target][test].astype(str).tolist()
            )


if __name__ == "__main__":
    save("openml", comparisons())
