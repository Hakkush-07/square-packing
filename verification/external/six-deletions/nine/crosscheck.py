"""Replay the same data with a second geometric checker and a lower threshold."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from verify import CROSS, account, compile_checker


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4, choices=range(1, 65), metavar="1..64")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    jobs = args.jobs
    with TemporaryDirectory() as folder:
        data = Path(folder) / "all-images.txt"
        with data.open("w") as out:
            total = sum(account(out))
        print("Cost", total, "threshold", CROSS, "margin", 75 * CROSS - total)
        exe = Path(folder) / "cross"
        compile_checker("cross.cpp", exe, args.sanitize)

        def worker(i):
            reply = subprocess.check_output(
                [exe, ROOT / "lines.txt", data, str(i), str(jobs)], text=True
            )
            tag, *nums = reply.split()
            j, roots, visits, leaves, empty, depth, cost, margin = map(int, nums)
            assert tag == "PASS" and j == i and cost == total and cost + margin == 75 * CROSS
            assert roots == 16 * len(range(i, 6400, jobs))
            assert 2 * (leaves + empty) == roots + visits and 0 <= depth <= 54
            return roots, visits, leaves, empty, depth

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            runs = list(pool.map(worker, range(jobs)))
        roots, nodes, leaves, empty, depths = zip(*runs)
        assert sum(roots) == 102400
        print("PASS s(75) = 9. Subroots", sum(roots), "visits", sum(nodes),
              "covered", sum(leaves), "empty", sum(empty), "max depth", max(depths))


if __name__ == "__main__":
    main()
