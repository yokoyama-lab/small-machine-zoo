#!/usr/bin/env python3
"""Classify the map's 119031 one-sided classes with the existing Python closure checker.

CHECKED means both finite closure certificates passed the Python checker, not a Lean
nonuniversality theorem. UNKNOWN includes exhausted visit/closure fuel. Store the JSONL
outside the repository; it contains encoded machine tables and certificates.
"""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import time

ROOT = Path(__file__).resolve().parents[2]
EXPECTED_CLASSES = 2071479
EXPECTED_SIDES = {"negative": 83219, "positive": 35812}


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_selected(path):
    raw = path.read_bytes()
    if len(raw) != EXPECTED_CLASSES * 9:
        raise ValueError("wrong census length (expected 2071479 records of 9 bytes)")
    seen, selected, sides = set(), [], Counter()
    for code, feat in struct.iter_unpack("<QB", raw):
        if code >> 40 or code in seen or feat & 7 > 5:
            raise ValueError("invalid or duplicate census record")
        seen.add(code)
        pos, neg = bool(feat & 8), bool(feat & 16)
        if feat & 7 == 5 and pos != neg:
            side = "positive" if pos else "negative"
            selected.append((code, feat, side))
            sides[side] += 1
    if sides != EXPECTED_SIDES:
        raise ValueError(f"one-sided class counts changed: {dict(sides)}")
    return selected


def table_of(code, feat, census):
    slots = census.unpack(code)
    if any(c > 24 for c in slots) or not census.valid(slots):
        raise ValueError(f"invalid transition table: {code:010x}")
    # Independently recompute classification from the table rather than trusting the byte.
    if census.category(slots) != feat:
        raise ValueError(f"feature byte disagrees with the Python classification: {code:010x}")
    return {(i // 2, i % 2): (w, d, q)
            for i, c in enumerate(slots) if c for q, w, d in [census.dec(c)]}


def certificate(tbl, checker):
    cert = checker.closure(tbl)
    if cert is None:
        return None
    if not checker.closedR(tbl, *cert):
        raise ValueError("generated closure certificate failed replay")
    words, bound = cert
    return {"words": [list(w) for w in words], "bound": bound}


def classify(tbl, checker):
    right = certificate(tbl, checker)
    left = certificate(checker.mirror(tbl), checker)
    return {"status": "CHECKED" if right is not None and left is not None else "UNKNOWN",
            "right": right, "left": left}


def replay(row, tbl, checker):
    for side, table in [("right", tbl), ("left", checker.mirror(tbl))]:
        cert = row[side]
        if cert is not None:
            words = [tuple(w) for w in cert["words"]]
            if not checker.closedR(table, words, cert["bound"]):
                raise ValueError("checkpoint certificate failed replay")
    expected = "CHECKED" if row["right"] is not None and row["left"] is not None else "UNKNOWN"
    if row["status"] != expected:
        raise ValueError("checkpoint status disagrees with certificates")


def run(args):
    if not 0 <= args.shard < args.shards or args.shards < 1:
        raise ValueError("require 0 <= shard < shards")
    if min(args.visit_fuel, args.closure_fuel) < 1:
        raise ValueError("fuel must be positive")
    checker_path = ROOT / "legacy/small-urtm/tools/small_nf_survey.py"
    census_path = Path(__file__).with_name("check.py")
    checker = load("small_nf", checker_path)
    census = load("census", census_path)
    checker.VISIT_FUEL, checker.CLOSURE_FUEL = args.visit_fuel, args.closure_fuel
    selected = read_selected(args.census)[args.shard::args.shards]
    total = len(selected)
    if args.limit is not None:
        if args.limit < 1:
            raise ValueError("limit must be positive")
        selected = selected[:args.limit]
    meta = {"format": 1, "census_sha256": digest(args.census),
            "scanner_sha256": digest(Path(__file__)), "checker_sha256": digest(checker_path),
            "classifier_sha256": digest(census_path), "visit_fuel": args.visit_fuel,
            "closure_fuel": args.closure_fuel, "shard": args.shard, "shards": args.shards,
            "limit": args.limit, "selected": len(selected), "full_shard": total,
            "evidence_level": 3}
    args.out.mkdir(parents=True, exist_ok=True)
    metadata = args.out / "metadata.json"
    records = args.out / "results.jsonl"
    if metadata.exists():
        if json.loads(metadata.read_text()) != meta:
            raise ValueError("checkpoint metadata differs; use a new output directory")
    else:
        if records.exists():
            raise ValueError("results exist without metadata")
        metadata.write_text(json.dumps(meta, indent=2) + "\n")
    counts, sides, start = Counter(), Counter(), time.monotonic()
    done = 0
    if records.exists():
        # A torn last write is not accepted. Preserve it for inspection, then retry the case.
        raw = records.read_bytes()
        if raw and not raw.endswith(b"\n"):
            end = raw.rfind(b"\n") + 1
            with (args.out / "torn-writes.bin").open("ab") as f:
                f.write(raw[end:] + b"\n")
            records.write_bytes(raw[:end])
        with records.open() as f:
            for line in f:
                row = json.loads(line)
                if done >= len(selected):
                    raise ValueError("checkpoint has more records than this shard")
                code, feat, side = selected[done]
                if row["code"] != f"{code:010x}" or row["side"] != side:
                    raise ValueError("checkpoint order or class changed")
                replay(row, table_of(code, feat, census), checker)
                counts[row["status"]] += 1
                sides[f'{side}:{row["status"]}'] += 1
                done += 1
    with records.open("a", buffering=1) as f:
        for code, feat, side in selected[done:]:
            row = {"code": f"{code:010x}", "side": side,
                   **classify(table_of(code, feat, census), checker)}
            f.write(json.dumps(row, separators=(",", ":")) + "\n")
            counts[row["status"]] += 1
            sides[f'{side}:{row["status"]}'] += 1
            done += 1
            if done % 1000 == 0:
                print(json.dumps({"completed": done, "counts": dict(counts)}), flush=True)
    summary = {**meta, "completed": done, "counts": dict(counts), "by_side": dict(sides),
               "seconds_this_invocation": round(time.monotonic() - start, 3),
               "results_sha256": digest(records), "full_shard_complete": done == total,
               "claim": "Python closure certificates only; not a Lean nonuniversality result"}
    (args.out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    if done == total:
        (args.out / "DONE").write_text("COMPLETE (CHECKED and UNKNOWN both retained)\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("census", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--shards", type=int, default=8)
    ap.add_argument("--visit-fuel", type=int, default=16)
    ap.add_argument("--closure-fuel", type=int, default=12)
    ap.add_argument("--limit", type=int, help="pilot only; does not mark a partial shard complete")
    run(ap.parse_args())
