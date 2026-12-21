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
import obstruction
from nine import verify as side_nine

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


def check_shared_cells():
    """Check the handoff from the pinned side-15 corner to sides 12 and 13."""
    from upstream.analytical.eighteen import verify as prior

    source = prior.decode()
    reference = prior.make(source, 15)
    for k, split, window in [(12, 48, 56), (13, 62, 70)]:
        board = prior.seam12(source) if k == 12 else prior.make(source, k)
        # The tile projects strictly below window/10 in both coordinates.
        assert 100 * split + 709 < 100 * window
        assert all(board[p][:window] == reference[p][:window] for p in range(window))
        assert window <= 10 * k - 58  # identical area patch within this window
        # Outside the shared cells the original program tests the actual board.
        # At side 13, even the outermost such cell gets the entire supplement.
        if k == 13:
            assert 500 * k + 709 <= 7500
            assert prior.CORNER + 495000 == prior.WALL
        for i, j, x, y in [(15, 30, 28, 56), (12, 25, 28, 56), (55, 5, 111, 11)]:
            if i == 55 and k != 12:
                continue
            assert (max(i, j) < split) == (i != 55)
            # The point is in the inscribed disk throughout the cell.
            dx = max(abs(2*i-x), abs(2*i+2-x))
            dy = max(abs(2*j-y), abs(2*j+2-y))
            assert dx*dx + dy*dy < 100
    print("PASS common windows, point bonuses and side-13 supplement.")


def check_layout():
    """Compare the Lean fields with the actual arrays used by the pose checks."""
    a, c = verify.decode()
    board = verify.corrected(a, c, 14, 14)
    corner = verify.arrays(a, c, 15, 15)
    wall, _ = verify.wall(a)
    # Only the 76 by 76 window can meet a corner tile. Wall segments
    # in the two directions occupy disjoint parts of the input array.
    fields = (("board", board, 141, 140), ("corner", corner, 76, 76),
              ("along", wall, 59, 90), ("across", wall, 91, 58))
    def compare(name, expected):
        if list(map(int, sys.stdin.readline().split())) != expected:
            raise ValueError(f"Lean layout differs in {name}")

    for name, grid, rows, cols in fields:
        for p in range(rows):
            compare(f"{name} row {p}", grid[p][:cols])
    for k, r in [(6, 28), (7, 30), (8, 39), (9, 40)]:
        for p, row in enumerate(obstruction.frozen_grid(c, k, r)):
            compare(f"frozen side {k} row {p}", row)
    for p, row in enumerate(side_nine.load("lines.txt")):
        compare(f"side-nine row {p}", row)
    for i, (weight, *values) in enumerate(side_nine.load("selectors.txt")[1:]):
        for j, image in enumerate(side_nine.expand(values)):
            compare(f"selector {i} image {j}", [weight, *image])
    if sys.stdin.read():
        raise ValueError("Unexpected trailing Lean layout data")
    print("PASS corrected board, local measures, frozen corners and side-nine data.")


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inputs", action="store_true", help="only export exact data for Lean")
    mode.add_argument("--check-layout", action="store_true", help="check Lean segment weights on stdin")
    args = parser.parse_args()
    os.environ.setdefault("CXX", "g++")
    verify.check_files()
    if args.check_layout:
        check_layout()
        return
    if args.inputs:
        with redirect_stdout(StringIO()):
            _, _, inputs = verify.prepare()
        for row in [*inputs, *finite_inputs()]:
            print(*row)
        return

    # The data-only exports should still run with just the standard library.
    subprocess.run([sys.executable, "-IBu", BASE / "rules.py"], check=True)
    check_shared_cells()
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
