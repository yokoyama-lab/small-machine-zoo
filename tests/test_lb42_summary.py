import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("summary", ROOT / "tools/lb42/summarize_one_sided.py")
summary = importlib.util.module_from_spec(spec)
spec.loader.exec_module(summary)


class SummaryTests(unittest.TestCase):
    def setUp(self):
        selected = [(0, 13, "positive"), (1, 13, "positive")]
        for target, value in [("TOTAL", 2), ("SIDES", {"positive": 2})]:
            p = patch.object(summary, target, value)
            p.start()
            self.addCleanup(p.stop)
        for target, value in [("read_selected", selected), ("digest", "same")]:
            p = patch.object(summary.scan, target, return_value=value)
            p.start()
            self.addCleanup(p.stop)

    def summarize(self, dirs):
        return summary.summarize(dirs, Path("test-census.bin"))

    def fixture(self, root, shard, code=None):
        directory = Path(root) / str(shard)
        directory.mkdir()
        row = {"code": f"{shard if code is None else code:010x}", "side": "positive",
               "status": "UNKNOWN", "left": None, "right": None}
        raw = (json.dumps(row) + "\n").encode()
        (directory / "results.jsonl").write_bytes(raw)
        data = {k: "same" for k in summary.COMMON}
        data.update(shard=shard, shards=2, limit=None, evidence_level=3, full_shard_complete=True,
                    completed=1, selected=1, full_shard=1, counts={"UNKNOWN": 1},
                    by_side={"positive:UNKNOWN": 1}, results_sha256=hashlib.sha256(raw).hexdigest())
        (directory / "summary.json").write_text(json.dumps(data))
        return directory

    def test_complete_and_missing_shards(self):
        with tempfile.TemporaryDirectory() as d:
            dirs = [self.fixture(d, i) for i in range(2)]
            self.assertEqual(self.summarize(dirs)["counts"], {"CHECKED": 0, "UNKNOWN": 2})
            with self.assertRaisesRegex(ValueError, "missing shards"):
                self.summarize(dirs[:1])
            with self.assertRaisesRegex(ValueError, "duplicate shard"):
                self.summarize([dirs[0], dirs[0]])

    def test_duplicate_classes_and_tampered_results(self):
        with tempfile.TemporaryDirectory() as d:
            dirs = [self.fixture(d, i, code=0) for i in range(2)]
            with self.assertRaisesRegex(ValueError, "duplicate class"):
                self.summarize(dirs)
            with (dirs[0] / "results.jsonl").open("a") as f:
                f.write("{}\n")
            with self.assertRaisesRegex(ValueError, "hash mismatch"):
                self.summarize(dirs)

    def test_matching_counts_and_hashes_do_not_allow_substituted_class(self):
        with tempfile.TemporaryDirectory() as d:
            dirs = [self.fixture(d, 0), self.fixture(d, 1, code=42)]
            with self.assertRaisesRegex(ValueError, "disagrees with census"):
                self.summarize(dirs)

    def test_wrong_census_and_wrong_side(self):
        with tempfile.TemporaryDirectory() as d:
            dirs = [self.fixture(d, i) for i in range(2)]
            with patch.object(summary.scan, "digest", return_value="different"):
                with self.assertRaisesRegex(ValueError, "census hash mismatch"):
                    self.summarize(dirs)
            with patch.object(summary.scan, "read_selected", return_value=[
                    (0, 21, "negative"), (1, 13, "positive")]):
                with self.assertRaisesRegex(ValueError, "disagrees with census"):
                    self.summarize(dirs)


if __name__ == "__main__":
    unittest.main()
