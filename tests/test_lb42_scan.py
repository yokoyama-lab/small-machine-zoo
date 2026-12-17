"""Failure cases for the census/closure boundary; no fleet or Lean execution."""
import importlib.util
import argparse
from contextlib import redirect_stdout
import io
from pathlib import Path
import struct
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("scan", ROOT / "tools/lb42/scan_one_sided.py")
scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scan)


class ScanTests(unittest.TestCase):
    def setUp(self):
        self.checker = scan.load("nf", ROOT / "legacy/small-urtm/tools/small_nf_survey.py")
        self.table = {(0, 0): (0, 1, 1), (1, 0): (0, 1, 0)}

    def test_fuel_exhaustion_is_unknown(self):
        self.checker.VISIT_FUEL = 1
        row = scan.classify(self.table, self.checker)
        self.assertEqual(row["status"], "UNKNOWN")
        self.assertIsNone(row["right"])

    def test_positive_and_corrupt_certificate(self):
        row = scan.classify(self.table, self.checker)
        self.assertEqual(row["status"], "CHECKED")
        scan.replay(row, self.table, self.checker)
        row["right"]["words"] = []
        with self.assertRaisesRegex(ValueError, "failed replay"):
            scan.replay(row, self.table, self.checker)

    def test_unknown_cannot_be_promoted(self):
        with self.assertRaisesRegex(ValueError, "status disagrees"):
            scan.replay({"status": "CHECKED", "right": None, "left": None}, self.table, self.checker)

    def test_wrong_feature_and_invalid_slot(self):
        census = scan.load("census", ROOT / "tools/lb42/check.py")
        with self.assertRaisesRegex(ValueError, "feature byte"):
            scan.table_of(0, 13, census)
        with self.assertRaisesRegex(ValueError, "invalid transition"):
            scan.table_of(31, 13, census)

    def test_census_rejects_duplicates_truncation_and_changed_counts(self):
        with tempfile.TemporaryDirectory() as d, patch.object(scan, "EXPECTED_CLASSES", 2), \
                patch.object(scan, "EXPECTED_SIDES", {"positive": 2}):
            p = Path(d) / "census.bin"
            p.write_bytes(struct.pack("<QBQB", 1, 13, 2, 13))
            self.assertEqual(len(scan.read_selected(p)), 2)
            for payload, reason in [
                (p.read_bytes()[:-1], "length"),
                (struct.pack("<QBQB", 1, 13, 1, 13), "duplicate"),
                (struct.pack("<QBQB", 1, 13, 2, 21), "counts changed"),
                (struct.pack("<QBQB", 1, 13, 1 << 40, 13), "invalid"),
            ]:
                p.write_bytes(payload)
                with self.assertRaisesRegex(ValueError, reason):
                    scan.read_selected(p)

    def tiny_run(self, directory, limit=None):
        census = scan.load("census", ROOT / "tools/lb42/check.py")
        selected = []
        for symbol in (0, 1):
            slots = (census.enc(1, symbol, 1), 0, census.enc(0, symbol, 1), 0, 0, 0, 0, 0)
            selected.append((census.pack(slots), census.category(slots), "positive"))
        source = Path(directory) / "input.bin"
        source.write_bytes(b"test fixture")
        args = argparse.Namespace(census=source, out=Path(directory) / "out", shard=0, shards=1,
                                  limit=limit, visit_fuel=16, closure_fuel=12)
        return args, selected

    def test_resume_replays_and_recovers_torn_write(self):
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            args, selected = self.tiny_run(d)
            with patch.object(scan, "read_selected", return_value=selected):
                scan.run(args)
                records = args.out / "results.jsonl"
                original = records.read_bytes()
                # Simulate interruption halfway through the final record.
                lines = original.splitlines(keepends=True)
                records.write_bytes(lines[0] + lines[1][:10])
                (args.out / "DONE").unlink()
                scan.run(args)
                self.assertEqual(records.read_bytes(), original)
                self.assertTrue((args.out / "torn-writes.bin").exists())
                self.assertTrue((args.out / "DONE").exists())
                args.visit_fuel = 64
                with self.assertRaisesRegex(ValueError, "metadata differs"):
                    scan.run(args)

    def test_pilot_does_not_claim_full_completion(self):
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            args, selected = self.tiny_run(d, limit=1)
            with patch.object(scan, "read_selected", return_value=selected):
                scan.run(args)
            self.assertFalse((args.out / "DONE").exists())
            self.assertEqual(len((args.out / "results.jsonl").read_text().splitlines()), 1)


if __name__ == "__main__":
    unittest.main()
