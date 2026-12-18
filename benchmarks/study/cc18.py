"""Fit two prespecified classifiers on repeat zero, fold zero of each task."""

import json
from hashlib import md5, sha256
from io import StringIO
from pathlib import Path

from benchmarks.study.sources import Case, download
from sameverdict import Disagreement


def classification(folder: Path, task: int, dataset: int) -> tuple[dict, list[Case]]:
    import numpy as np  # ty: ignore[import-not-found]
    from scipy.io.arff import loadarff  # ty: ignore[import-not-found]
    from sklearn import ensemble, linear_model, pipeline, preprocessing  # ty: ignore[import-not-found]

    api = "https://www.openml.org/api/v1/json"
    spec = json.loads(download(folder / "task.json", f"{api}/task/{task}").read_bytes())
    inputs = {item["name"]: item for item in spec["task"]["input"]}
    source = inputs["source_data"]["data_set"]
    if int(source["data_set_id"]) != dataset:
        raise ValueError(f"Task {task} changed datasets.")
    target = source["target_feature"]
    info = json.loads(
        download(folder / "dataset.json", f"{api}/data/{dataset}").read_bytes()
    )["data_set_description"]
    raw = download(folder / "data.arff", info["url"]).read_bytes()
    if md5(raw, usedforsecurity=False).hexdigest() != info["md5_checksum"]:
        raise ValueError(f"Dataset {dataset} differs from the OpenML checksum.")
    url = inputs["estimation_procedure"]["estimation_procedure"]["data_splits_url"]
    splits = download(folder / "split.arff", url).read_bytes()
    rows, schema = loadarff(StringIO(raw.decode()))
    split, _ = loadarff(StringIO(splits.decode()))
    fold = split[(split["repeat"] == 0) & (split["fold"] == 0)]
    train, test = (
        np.sort(fold["rowid"][fold["type"] == part].astype(int))
        for part in (b"TRAIN", b"TEST")
    )
    if not np.array_equal(np.sort(np.concatenate([train, test])), np.arange(len(rows))):
        raise ValueError("Expected a partition of the source row positions.")

    x = np.column_stack([rows[name] for name in schema.names() if name != target])
    y = rows[target][train].astype(str)
    old = pipeline.make_pipeline(
        preprocessing.StandardScaler(), linear_model.LogisticRegression(max_iter=2000)
    )
    new = ensemble.RandomForestClassifier(n_estimators=100, n_jobs=1, random_state=0)
    a, b = (model.fit(x[train], y).predict(x[test]).tolist() for model in (old, new))
    ids = test.astype(str).tolist()
    predictions = list(zip(ids, a, b, strict=True))
    frozen = json.dumps(predictions).encode()
    (folder / "predictions.json").write_bytes(frozen)
    units = tuple(Disagreement(i, u, v) for i, u, v in predictions if u != v)

    def read() -> dict[str, str | float]:
        return dict(zip(ids, rows[target][test].astype(str).tolist(), strict=True))

    return {
        "dataset": dataset,
        "version": info["version"],
        "name": info["name"],
        "target": target,
        "licence": info["licence"],
        "data_sha256": sha256(raw).hexdigest(),
        "split_sha256": sha256(splits).hexdigest(),
        "predictions_sha256": sha256(frozen).hexdigest(),
    }, [Case("logistic", "forest", len(ids), units, read)]
