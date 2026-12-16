"""Replay the uniform wall, corner, both side-nine checks and the earlier finite certificates."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
import re
import subprocess
import sys

# The recommended isolated invocation (-I) excludes the script directory.
BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
import verify

PRIOR = ("analytical/ninetyfour", "eleven", "analytical/eighteen")


def replay(directory, *args, script="verify.py"):
    cmd = [sys.executable, "-EBsu", script, *args]
    result = subprocess.run(cmd, cwd=directory, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        result.check_returncode()
    return result.stdout


def finite_inputs():
    """Read actual costs and thresholds from the pinned finite replays."""
    for row in replay(BASE / "nine", "--inputs").splitlines():
        yield row.split()
    ten, eleven, rest = (replay(BASE / "upstream" / name, "--quick") for name in PRIOR)
    rows = ten.splitlines()
    line, selectors, points, total = map(int, re.findall(r"\d+", rows[-3]))
    threshold, margin = map(int, re.findall(r"\d+", rows[-2]))
    assert line + points + selectors == total == 94 * threshold - margin
    yield ("finite", 10, threshold, line + points, selectors)
    n, cost, margin, least = map(int, re.findall(r"\d+", eleven.splitlines()[-1]))
    assert n == 115 and cost + margin == n * verify.G and least >= verify.G
    yield ("finite", 11, verify.G, cost, 0)
    for k, row in zip((12, 13), rest.splitlines()[1:3], strict=True):
        side, n, line, patch, extra, points, margin, least = map(int, row.split())
        assert side == k and n == k * k - 6
        cost = line + patch + extra + points
        threshold, remainder = divmod(cost + margin, n)
        assert remainder == 0 and least >= threshold
        yield ("finite", k, threshold, cost, 0)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", action="store_true", help="only export exact data for Lean")
    args = parser.parse_args()
    os.environ.setdefault("CXX", "g++")
    verify.check_files()
    if args.inputs:
        with redirect_stdout(StringIO()):
            _, _, inputs = verify.prepare()
        for row in [*inputs, *finite_inputs()]:
            print(*row)
        return

    with ThreadPoolExecutor(4) as pool:
        jobs = {
            "uniform": pool.submit(replay, BASE),
            "nine": pool.submit(replay, BASE / "nine", "--sanitize"),
            "nine cross-check": pool.submit(replay, BASE / "nine", "--sanitize", script="crosscheck.py"),
        }
        for name in PRIOR:
            jobs[name] = pool.submit(replay, BASE / "upstream" / name, "--sanitize")
        for name, job in jobs.items():
            output = job.result()
            assert output.strip().splitlines()[-1].startswith("PASS")
            print(name, output, sep="\n", flush=True)
    print("PASS uniform rectangles, four corner obstructions and all finite replays.")


if __name__ == "__main__":
    main()
