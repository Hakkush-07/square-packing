"""Tests for the Lean replay driver and CI summary, independent of a Lean build."""

import os
from pathlib import Path
import subprocess
import tempfile
import threading
import unittest
from unittest.mock import patch

import ci_resources
import replay


class Replay(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for source in ["SquarePacking.lean", "SquarePacking/Example/Proof.lean",
                       "vendor/lin/CenteredMaximal/Example.lean",
                       "vendor/evand/Sqpack/Example.lean", "vendor/evand/above-int/AboveInt.lean",
                       "vendor/evand/above-int/AboveInt/Example.lean"]:
            path = self.root / source
            path.parent.mkdir(parents=True, exist_ok=True)
            path.touch()
        self.summary = self.root / "summary.md"
        self.driver = Path(__file__).resolve().with_name("replay.sh")
        lean = self.root / "lean"
        lean.write_text("""#!/usr/bin/env bash
set -eu
test "$1" = --stdin
grep -q 'replayFromImports mod.toName'
echo "$SQPACK_REPLAY_MODULE" >> calls
case "$MODE" in
  fail) echo 'proof error' >&2; exit 7 ;;
  wrong) echo 'Replayed Unrelated' ;;
  ok) echo "Replayed $SQPACK_REPLAY_MODULE" ;;
esac
""")
        lean.chmod(0o755)

    def invoke(self, mode, *args):
        return subprocess.run(
            ["bash", str(self.driver), *args], cwd=self.root, text=True,
            capture_output=True, timeout=20,
            env={**os.environ, "PATH": f"{self.root}{os.pathsep}{os.environ['PATH']}",
                 "GITHUB_STEP_SUMMARY": str(self.summary), "MODE": mode},
        )

    def test_every_source_once(self):
        result = self.invoke("ok", "--jobs", "2")
        self.assertEqual(result.returncode, 0, result.stderr)
        calls = (self.root / "calls").read_text().splitlines()
        self.assertCountEqual(calls, ["AboveInt", "AboveInt.Example", "CenteredMaximal.Example",
                                      "Sqpack.Example",
                                      "SquarePacking", "SquarePacking.Example.Proof"])
        self.assertIn("| 6 | 6 | 0 | 0 |", self.summary.read_text())
        self.assertIn("Slowest successful modules", self.summary.read_text())

    def test_two_workers_overlap(self):
        pair = threading.Barrier(2, timeout=5)

        def check(name):
            pair.wait()
            return (2.0 if name == "A" else 1.0), None

        with (patch.object(replay, "check", check), patch.object(replay, "report") as report,
              patch("builtins.print")):
            self.assertTrue(replay.replay(["A", "B", "C", "D"], 2))
        table = report.call_args.args[0]
        self.assertLess(table.index("| `A` | 2.00 |"), table.index("| `B` | 1.00 |"))

    def test_failure_drains_in_flight_and_stops(self):
        result = self.invoke("fail", "--jobs", "2")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("proof error", result.stderr)
        self.assertIn("status 7", result.stderr)
        text = self.summary.read_text()
        self.assertIn("| 6 | 0 | 2 | 4 |", text)
        self.assertIn("`AboveInt`", text)
        self.assertIn("`AboveInt.Example`", text)

    def test_wrong_success_confirmation(self):
        result = self.invoke("wrong")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Missing replay confirmation", result.stderr)
        self.assertIn("| 6 | 0 | 1 | 5 |", self.summary.read_text())

    def test_invalid_worker_count(self):
        result = self.invoke("ok", "--jobs", "0")
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse((self.root / "calls").exists())

    def test_incomplete_or_ambiguous_inventory(self):
        (self.root / "SquarePacking/Example.Proof.lean").touch()
        with self.assertRaises(ValueError):
            replay.modules(self.root)
        (self.root / "vendor/evand/above-int/AboveInt.lean").unlink()
        result = self.invoke("ok")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Module discovery failed", self.summary.read_text())
        self.assertFalse((self.root / "calls").exists())


class Resources(unittest.TestCase):
    def test_available_memory(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "meminfo"
            self.assertIsNone(ci_resources.memory_used(path))
            path.write_text("MemTotal: 1024 kB\nMemFree: 12 kB\nMemAvailable: 256 kB\n")
            self.assertEqual(ci_resources.memory_used(path), 768 * 1024)

    def test_phase_peaks_and_boundaries(self):
        def point(t, free, used):
            return {"time": t, "free": free * 2**30, "used": used * 2**30}

        marks = {"start": point(0, 14, 2), "built": point(90, 8, 3),
                 "replay": point(95, 7, 4), "finish": point(105, 7, 3)}
        text = ci_resources.summary(marks, [point(5, 5, 11), point(99, 6, 8)])
        self.assertIn("90.0 s | 14.00 → 8.00 | 5.00 | 2.00 → 3.00 | 11.00", text)
        self.assertIn("10.0 s | 7.00 → 7.00 | 6.00 | 4.00 → 3.00 | 8.00", text)

    def test_stopped_before_replay(self):
        row = {"free": 0, "used": None, "time": 1}
        text = ci_resources.summary({"start": row, "built": row, "finish": row}, [])
        self.assertIn("Kernel replay did not start", text)
        self.assertIn("Only the phase boundaries", text)
        self.assertIn("n/a", text)


if __name__ == "__main__":
    unittest.main()
