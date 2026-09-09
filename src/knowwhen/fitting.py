"""Train-only estimator and geometry fitting shared by both research protocols."""

from sklearn.decomposition import PCA
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.neural_network import MLPClassifier
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler


def fit_predictor(dataset, split, model, seed):
    """Fit a predictor and PCA geometry on Train only.

    Histogram boosting is available to the repair study. The frozen original
    protocol and its model choices remain logistic regression and the MLP.
    """
    if model == "logistic":
        estimator = LogisticRegression(max_iter=1000, random_state=seed)
    elif model == "mlp":
        estimator = MLPClassifier(
            hidden_layer_sizes=(64,),
            max_iter=500,
            early_stopping=True,
            n_iter_no_change=30,
            random_state=seed,
        )
    elif model == "histogram":
        estimator = HistGradientBoostingClassifier(
            max_iter=200, early_stopping=False, random_state=seed
        )
    else:
        msg = f"Unknown model: {model}."
        raise ValueError(msg)
    predictor = make_pipeline(StandardScaler(), estimator)
    predictor.fit(dataset.features[split.train], dataset.labels[split.train])
    # A shared, training-only geometry makes neighborhood comparisons fair.
    geometry = make_pipeline(
        StandardScaler(), PCA(n_components=0.95, svd_solver="full")
    )
    geometry.fit(dataset.features[split.train])
    return predictor, geometry
