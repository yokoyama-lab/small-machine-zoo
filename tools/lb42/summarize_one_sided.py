#!/usr/bin/env python3
"""Aggregate completed shards, checking their hashes, coverage and result accounting.

This checks the bookkeeping, not the mathematical soundness of the Python checker.
"""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path

TOTAL = 119031
SIDES = {"negative": 83219, "positive": 35812}
COMMON = ("format", "census_sha256", "scanner_sha256", "checker_sha256", "classifier_sha256",
          "visit_fuel", "closure_fuel", "shards", "limit", "evidence_level")
spec = importlib.util.spec_from_file_location("one_sided_scan", Path(__file__).with_name("scan_one_sided.py"))
scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scan)


def summarize(directories, census):
    selected = scan.read_selected(census)
    census_hash = scan.digest(census)
    if len(selected) != TOTAL:
        raise ValueError("wrong number of selected census classes")
    common, seen_shards, seen_codes, counts, by_side, hashes = None, set(), set(), Counter(), Counter(), {}
    certificates, max_words, max_length, max_bound = Counter(), 0, 0, 0
    for directory in directories:
        s = json.loads((directory / "summary.json").read_text())
        fields = {k: s[k] for k in COMMON}
        if common is None:
            common = fields
        if fields != common or s["limit"] is not None or s["evidence_level"] != 3:
            raise ValueError("inconsistent versions/fuel or a pilot result")
        if s["census_sha256"] != census_hash:
            raise ValueError("census hash mismatch")
        shard, n = s["shard"], s["shards"]
        if n < 1 or not 0 <= shard < n or shard in seen_shards:
            raise ValueError("invalid or duplicate shard")
        expected = len(range(shard, TOTAL, n))
        if not s["full_shard_complete"] or any(s[k] != expected for k in ("completed", "selected", "full_shard")):
            raise ValueError("incomplete shard")
        raw = (directory / "results.jsonl").read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        if sha != s["results_sha256"] or not raw.endswith(b"\n"):
            raise ValueError("results hash mismatch or torn write")
        local, local_sides = Counter(), Counter()
        rows = raw.splitlines()
        if len(rows) != expected:
            raise ValueError("wrong shard record count")
        for line, (expected_code, _, expected_side) in zip(rows, selected[shard::n]):
            row = json.loads(line)
            code, side, status = row["code"], row["side"], row["status"]
            if code in seen_codes or side not in SIDES or status not in ("CHECKED", "UNKNOWN"):
                raise ValueError("duplicate class or invalid result")
            if code != f"{expected_code:010x}" or side != expected_side:
                raise ValueError("result class, order or side disagrees with census")
            if status != ("CHECKED" if row["right"] is not None and row["left"] is not None else "UNKNOWN"):
                raise ValueError("status disagrees with certificates")
            for direction in ("right", "left"):
                cert = row[direction]
                if cert is not None:
                    certificates[json.dumps(cert, sort_keys=True)] += 1
                    max_words = max(max_words, len(cert["words"]))
                    max_length = max(max_length, max(map(len, cert["words"]), default=0))
                    max_bound = max(max_bound, cert["bound"])
            seen_codes.add(code)
            local[status] += 1
            local_sides[f"{side}:{status}"] += 1
        if sum(local.values()) != expected or dict(local) != s["counts"] or dict(local_sides) != s["by_side"]:
            raise ValueError("summary accounting disagrees with records")
        seen_shards.add(shard)
        counts.update(local)
        by_side.update(local_sides)
        hashes[str(shard)] = sha
    if common is None or seen_shards != set(range(common["shards"])) or len(seen_codes) != TOTAL:
        raise ValueError("missing shards or incomplete class coverage")
    for side, expected in SIDES.items():
        if sum(by_side[f"{side}:{status}"] for status in ("CHECKED", "UNKNOWN")) != expected:
            raise ValueError("wrong side counts")
    return {**common, "classes": TOTAL,
            "counts": {k: counts[k] for k in ("CHECKED", "UNKNOWN")}, "by_side": dict(by_side),
            "census_membership_verified": True,
            "aggregator_sha256": scan.digest(Path(__file__)),
            "certificate_statistics": {"total": sum(certificates.values()),
                "distinct_ordered_certificates": len(certificates), "max_words": max_words,
                "max_word_length": max_length, "max_bound": max_bound},
            "results_sha256_by_shard": hashes,
            "claim": "Python closure certificates only; not a Lean nonuniversality result"}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--census", type=Path, required=True)
    ap.add_argument("directories", nargs="+", type=Path)
    args = ap.parse_args()
    print(json.dumps(summarize(args.directories, args.census), indent=2))
