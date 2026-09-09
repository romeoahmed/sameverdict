"""Small, shared definitions of the frozen experimental search space."""

DATASETS = ("local_noise", "uniform_noise", "moons", "digits", "covertype")
EXTRA_DATASETS = ("spambase", "banknote")
REPAIR_DATASETS = ("magic", "htru2", "letter")

NEIGHBORS = (10, 25, 50)
STRENGTHS = (0.0, 0.25, 0.5, 0.75, 1.0)
MODELS = ("logistic", "mlp")


def candidate_parameters(method):
    """Enumerate candidates in the order used to break exact validation ties."""
    if method not in {"residual", "local_error", "blend", "shrinkage"}:
        msg = f"Unknown local selection method: {method}."
        raise ValueError(msg)
    return tuple(
        {"k": k} if method == "local_error" else {"k": k, "strength": strength}
        for strength in ((1.0,) if method == "local_error" else STRENGTHS)
        for k in reversed(NEIGHBORS)
    )


def selector_names(*, extended):
    """Return every required selector, including nested reference budgets."""
    names = {
        "maximum_probability",
        "entropy",
        "probability_margin",
        "logit_margin",
        "temperature",
        "random",
        "trust",
        "blend",
        *(
            method + suffix
            for method in ("residual", "local_error")
            for suffix in ("", "_50", "_25")
        ),
    }
    return (
        names | {"shrinkage", "confidence_residual", "shuffled_residual"}
        if extended
        else names
    )


REPAIR_PROTOCOL = "paired-repair-v1"
REPAIR_MODELS = ("logistic", "mlp", "histogram")
COVERAGES = (0.8, 0.9)
CAPS = (0.025, 0.05, 0.1, 1.0)
PAIR_LOOKS = (8, 16, 32, 64, 128, 256, 512)
CERTIFICATES = ("paired", "separate", "serfling")
ALPHA = 0.05


def proposal_specs():
    """Return the fixed candidate order, with unmodified confidence scores first."""
    return (
        *(
            {"method": method}
            for method in (
                "maximum_probability",
                "entropy",
                "probability_margin",
                "logit_margin",
                "temperature",
            )
        ),
        *(
            {"method": method, **parameters}
            for method in ("residual", "blend", "local_error")
            for parameters in candidate_parameters(method)
        ),
        *({"method": "lore", "gamma": gamma} for gamma in (0.1, 0.4, 1.6)),
        *(
            {"method": "delta_knn", "k": k, "weight": weight}
            for k in (50, 25, 10)
            for weight in (0.0, 0.1, 1.0, 10.0)
        ),
        {"method": "error_boosting"},
    )
