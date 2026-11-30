"""The frozen budget design and the factors that vary between trials."""

from knowwhen.artifacts import read_json
from knowwhen.protocol import ALPHA, PAIR_LOOKS

PROTOCOL = "knowwhen-budget-v1-dev"
DATASETS = ("digits", "magic")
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
TRIAL_FILES = (
    "config.json",
    "plan.json",
    "queries.json",
    "decision.json",
    "evaluation.json",
)


def development_config(dataset="digits", total=256, fraction=0.5, *, seed=9100):
    """Describe one condition of the frozen development protocol."""
    return {
        "protocol": PROTOCOL,
        "dataset": dataset,
        "split_seed": seed,
        "pool_seed": seed + 1,
        "tie_seed": seed + 2,
        "query_seed": seed + 3,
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
    if config.keys() != development_config().keys():
        raise ValueError("Unexpected budget condition fields.")
    if config["protocol"] != PROTOCOL or config["dataset"] not in DATASETS:
        raise ValueError("Unsupported budget development condition.")
    if (
        type(config["total_budget"]) is not int
        or config["total_budget"] not in TOTALS
        or config["history_fraction"] not in HISTORY_FRACTIONS
    ):
        raise ValueError("Unsupported budget allocation.")
    for key in ("split_seed", "pool_seed", "tie_seed", "query_seed"):
        if type(config[key]) is not int or not 0 <= config[key] < 2**32 - 2:
            raise ValueError(f"Invalid seed: {key}.")


def read_config(path):
    """Read compact conditions or check the explicit design in historical trials."""
    config = read_json(path)
    if "check_rule" in config:
        rule = config["check_rule"]
        if (
            config["purpose"] != "development"
            or config["model"] != MODEL
            or config["coverage"] != COVERAGE
            or config["validation_labels"] != VALIDATION_LABELS
            or config["candidates"] != list(CANDIDATES)
            or config["selection_rule"] != "accepted_error_count_then_candidate_order"
            or rule["method"] != "paired"
            or rule["pair_looks"] != list(PAIR_LOOKS)
            or rule["coverage_divisor"] != AUDIT_DIVISOR
            or rule["family_alpha"] != ALPHA
            or rule["alpha_rule"]
            != "use_all_original_unique_capped_looks_before_budget_filter"
            or rule["matching"] != "proposal_score_ascending"
        ):
            raise ValueError(
                "Historical condition differs from the frozen budget protocol."
            )
        config = {key: config[key] for key in development_config()}
    validate_config(config)
    return config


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


def read_plan(path):
    """Read the frozen proposal, compacting the original handoff representation."""
    plan = read_json(path)
    if "selection_evidence" in plan:
        plan["validation_errors"] = plan.pop("selection_evidence")["accepted_errors"]
        if sample_ids(plan.pop("proposed_ids")) != acceptance_sets(plan)[1]:
            raise ValueError("Historical proposal disagrees with its exchanges.")
        del plan["protocol"], plan["frozen"]
    return plan


def purchases(record, plan, limit):
    """Read paid pairs in order and reconcile explicit IDs in historical ledgers."""
    historical = isinstance(record, dict)
    events = record["events"] if historical else record
    outgoing, incoming = plan["outgoing_ids"], plan["incoming_ids"]
    if 2 * len(events) > limit:
        raise ValueError("Recorded purchases exceed the audit budget.")
    seen = set()
    for step, event in enumerate(events, 1):
        index, labels = event["pair_index"], event["labels"]
        if (
            type(index) is not int
            or not 0 <= index < len(outgoing)
            or index in seen
            or len(labels) != 2
            or any(type(label) is not int for label in labels)
        ):
            raise ValueError(f"Invalid purchase at step {step}.")
        if historical and (
            event["queried_ids"] != [outgoing[index], incoming[index]]
            or event["step"] != step
            or event["audit_labels"] != 2 * step
        ):
            raise ValueError(
                f"Historical purchase disagrees with frozen pair at step {step}."
            )
        seen.add(index)
    return events


def evaluation_counts(evaluation):
    """Read fixed-model counts from compact or historical evaluation records."""
    if "baseline" in evaluation:
        return {
            "accepted": evaluation["baseline"]["accepted"],
            **{
                f"{key}_errors": evaluation[key]["errors"]
                for key in ("baseline", "proposed", "final")
            },
            "batch_errors": evaluation["batch_errors"],
            "batch_size": evaluation["batch_size"],
        }
    return evaluation
