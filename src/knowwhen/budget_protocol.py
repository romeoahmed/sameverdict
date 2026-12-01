"""The frozen budget design and the factors that vary between trials."""

PROTOCOL = "knowwhen-budget-v1-dev"
EXCHANGE_SIZE = "knowwhen-exchange-size-v1"
DATASETS = ("digits", "magic")
EXCHANGE_DATASETS = (*DATASETS, "local_noise", "uniform_noise")
TOTALS = (128, 256)
HISTORY_FRACTIONS = (0.25, 0.5, 0.75)
MODEL = "logistic"
COVERAGE = 0.8
VALIDATION_LABELS = 32
AUDIT_DIVISOR = 2  # The budget protocol retains the original two-coverage allocation.
HISTORY_NEIGHBORS = 10
CANDIDATES = (
    {"method": "maximum_probability"},
    {"method": "local_error", "k": HISTORY_NEIGHBORS},
    {"method": "blend", "k": HISTORY_NEIGHBORS, "weight": 0.5},
)


def budget_config(
    dataset="digits", total=256, fraction=0.5, *, seed=9100, protocol=PROTOCOL
):
    """Describe one label-budget condition."""
    return {
        "protocol": protocol,
        "dataset": dataset,
        "split_seed": seed,
        "total_budget": total,
        "history_fraction": fraction,
    }


def allocation(config):
    """Allocate the budget remaining after the Validation purchase."""
    remaining = config["total_budget"] - VALIDATION_LABELS
    history = int(remaining * config["history_fraction"])
    return {
        "history": history,
        "validation": VALIDATION_LABELS,
        "audit": remaining - history,
    }


def validate_config(config):
    """Check the design before purchasing labels."""
    if config.keys() != budget_config().keys():
        raise ValueError("Unexpected budget condition fields.")
    if config["protocol"] == EXCHANGE_SIZE:
        if (
            config["dataset"] not in EXCHANGE_DATASETS
            or config["total_budget"] != 256
            or config["history_fraction"] != 0.5
        ):
            raise ValueError("Unsupported exchange-size condition.")
    elif config["protocol"] != PROTOCOL or config["dataset"] not in DATASETS:
        raise ValueError("Unsupported budget development condition.")
    if (
        type(config["total_budget"]) is not int
        or config["total_budget"] not in TOTALS
        or config["history_fraction"] not in HISTORY_FRACTIONS
    ):
        raise ValueError("Unsupported budget allocation.")
    if (
        type(config["split_seed"]) is not int
        or not 0 <= config["split_seed"] < 2**32 - 2
    ):
        raise ValueError("Invalid split seed.")


def sample_ids(values):
    """Read distinct integer sample IDs from a JSON array."""
    if not isinstance(values, list) or any(type(item) is not int for item in values):
        raise ValueError("Expected a list of integer sample IDs.")
    ids = set(values)
    if len(ids) != len(values):
        raise ValueError("Repeated sample IDs.")
    return ids


def acceptance_sets(plan):
    """Reconstruct fixed-count acceptance from the baseline and disjoint exchanges."""
    baseline = sample_ids(plan["baseline_ids"])
    outgoing = sample_ids(plan["outgoing_ids"])
    incoming = sample_ids(plan["incoming_ids"])
    if (
        not outgoing <= baseline
        or baseline & incoming
        or len(incoming) != len(outgoing)
    ):
        raise ValueError("Invalid fixed-count exchange.")
    return baseline, (baseline - outgoing) | incoming
