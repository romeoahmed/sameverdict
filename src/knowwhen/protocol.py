"""Small, shared definitions of the frozen experimental search space."""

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
