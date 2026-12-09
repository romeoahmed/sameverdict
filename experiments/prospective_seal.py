"""Compare independent screens, then bind the matching and 512 draws to one key."""

import csv
import json
import secrets
import subprocess
from hashlib import sha256
from math import factorial
from pathlib import Path

from knowwhen import derive_rank
from knowwhen.sampling import memberships, orders, permutation

from .prospective_inputs import compact, digest, save


def read(path: Path):
    """Read a canonical screen artifact."""
    return json.loads(path.read_bytes())


def identical(first: Path, second: Path) -> dict[str, str]:
    """Compare inventories and every byte, including private row traces."""
    if first.samefile(second):
        raise ValueError("Two independent screen directories are required.")
    names = sorted(str(p.relative_to(first)) for p in first.rglob("*") if p.is_file())
    if not names or set(names) != {
        str(p.relative_to(second)) for p in second.rglob("*") if p.is_file()
    }:
        raise ValueError("Screen inventories differ or are empty.")
    hashes = {}
    for name in names:
        with (first / name).open("rb") as left, (second / name).open("rb") as right:
            h = sha256()
            while chunk := left.read(1 << 20):
                if chunk != right.read(len(chunk)):
                    raise ValueError(f"Independent screens disagree on {name}.")
                h.update(chunk)
            if right.read(1):
                raise ValueError(f"Independent screens disagree on the size of {name}.")
        hashes[name] = h.hexdigest()
    return hashes


def schedule(screen: Path, master: str) -> tuple[dict, dict]:
    """Freeze random pairs and verify every registered draw."""
    coverage = {
        "draw_domains": 0,
        "stratum_domains": 0,
        "paired_decodes": 0,
        "match_domains": 0,
    }
    matching = {}
    with (screen / "screen.csv").open(newline="") as file:
        rows = list(csv.DictReader(file))
    seen, splits = set(), set()
    for row in rows:
        dataset = row["dataset"]
        target = row["target"] if dataset == "acs2018" else int(row["target"])
        block = int(row["block"])
        batch = (dataset, target, block)
        n, s, r = (int(row[k]) for k in ("N", "S", "O"))
        equal = row["old"].endswith("80")
        tag = f"{dataset}-{target}-{block}"
        if equal and tag not in matching:
            plans = read(screen / "plans" / f"{tag}.json")["accepted"]
            outgoing = sorted(set(plans["LR80"]) - set(plans["RF80"]))
            incoming = sorted(set(plans["RF80"]) - set(plans["LR80"]))
            rank = derive_rank(
                master, compact(["match", *batch, "LR80-RF80", r]), factorial(r)
            )
            pairs = [
                (i, incoming[j])
                for i, j in zip(outgoing, permutation(r, rank), strict=True)
            ]
            matching[tag] = {
                "LR80-RF80": pairs,
                "RF80-LR80": sorted((j, i) for i, j in pairs),
            }
            coverage["match_domains"] += 1
        domains = [("draw", *batch, n)]
        if equal:
            domains.append(("draw", *batch, s + r))
        if int(row["diag8"]):
            domains.extend(
                ("stratum", *batch, (row["old"], row["new"]), h, size)
                for h in ("S", "O", "I")
                if (size := int(row[h]))
            )
        for domain in domains:
            size = domain[-1]
            limit = factorial(size)
            paired = equal and domain[0] == "draw" and size == s + r
            verify_split = paired and (batch, s, r) not in splits
            if domain in seen and not verify_split:
                continue
            for j in range(512):
                rank = derive_rank(master, compact([*domain, j]), limit)
                if domain not in seen:
                    if sorted(permutation(size, rank)) != list(range(size)):
                        raise ValueError("Invalid single-urn permutation.")
                    coverage[domain[0] + "_domains"] += 1
                if verify_split:
                    (single, pairs), residual = orders(s, r, rank)
                    choices = list(memberships(s, r, residual))
                    if (
                        sorted(single) != list(range(s))
                        or sorted(pairs) != list(range(r))
                        or choices.count(0) != s
                        or choices.count(1) != r
                    ):
                        raise ValueError("Invalid paired permutation.")
                    coverage["paired_decodes"] += 1
            seen.add(domain)
            if verify_split:
                splits.add((batch, s, r))
    return matching, coverage


def seal(first: Path, repeat: Path, results: Path, receipt: dict) -> None:
    """Issue the design seal only after both complete pre-key traces agree."""
    files = identical(first, repeat)
    location = first.with_name(first.name + "-seal")
    location.mkdir(exist_ok=False)
    public = results / "v03-seal.json"
    table = results / "v03-screen.csv"
    if public.exists() or table.exists():
        raise FileExistsError("A published screen or seal already exists.")
    master = secrets.token_hex(32)
    save(location / "master.json", master)
    matching, counts = schedule(first, master)
    save(location / "matching.json", matching)
    # Bind all file names and digests to one portable root; no local absolute paths.
    save(location / "files.json", files)
    ties = read(first / "ties.json")
    for batch in ties.values():
        for model in batch.values():
            for tally in model.values():
                if isinstance(tally, dict):
                    del tally["score"]
    manifest = {
        "methods_commit": "b80a728",
        "pipeline_commit": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], text=True
        ).strip(),
        "protocol_sha256": digest(Path("docs/protocol-v0.3.md")),
        "lock_sha256": digest(Path("uv.lock")),
        "master": master,
        "ranks": 512,
        "rank_schema": "knowwhen.rank.v1",
        "acquisition": receipt,
        "cohorts": read(first / "domains.json"),
        "overlap": read(first / "overlap.json"),
        "fits": read(first / "fit.json"),
        "ties": ties,
        "screen_sha256": files["screen.csv"],
        "files_sha256": digest(location / "files.json"),
        "identical_files": len(files),
        "random_matching_sha256": digest(location / "matching.json"),
        "batch_digests": {
            k: v for k, v in files.items() if k.startswith(("plans/", "designs/"))
        },
        "schedule_checks": counts,
        "method_settings": {
            "alpha": "1/20",
            "budgets": [32, 64, 128],
            "controls": ["retain", "switch"],
            "paired_id": [
                "pooled-sign",
                "directional/pooled",
                "pooled",
                "terminal",
                "rate/pooled",
            ],
            "paired_difficulty_and_random": ["pooled-sign", "pooled"],
            "unpaired": ["terminal", "anytime"],
            "rate_sign_weight": "3/4",
            "reject_equal": "1/2",
            "reject_unequal": "1/4",
            "income_loss": [["0", "1/3"], ["1", "0"]],
            "diagnostic_budget": 8,
        },
    }
    results.mkdir(parents=True, exist_ok=True)
    table.write_bytes((first / "screen.csv").read_bytes())
    public.write_text(
        json.dumps(manifest, sort_keys=True, indent=2) + "\n", encoding="utf8"
    )
