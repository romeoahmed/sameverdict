"""Classifier construction and Train-only neighborhood geometry."""

from sklearn.decomposition import PCA
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.neural_network import MLPClassifier
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler


def classifier_pipeline(model, seed):
    """Construct a fresh scaler and classifier with the study hyperparameters."""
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
    return make_pipeline(StandardScaler(), estimator)


def fit_predictor(dataset, split, model, seed):
    """Fit a predictor and PCA geometry on Train only."""
    predictor = classifier_pipeline(model, seed)
    train_features = dataset.features[split.train]
    predictor.fit(train_features, dataset.labels[split.train])
    geometry = make_pipeline(
        StandardScaler(), PCA(n_components=0.95, svd_solver="full")
    )
    geometry.fit(train_features)
    return predictor, geometry
