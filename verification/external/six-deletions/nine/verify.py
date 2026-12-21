"""Replay the side-nine certificate or export its integer budgets."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
G = 10**9
PRIMARY = 997_950_000
CROSS = 997_500_000
HASHES = {
    "lines.txt": "e36a32f0d7073e4f0a4a4e0b25c04652a3b3d005400d68b341f0e0496dac05f2",
    "selectors.txt": "a0e6c8a447b726916f2d9832ab6d635bcb50530afea6d19efc6e5d63dd6577ff",
}
KNOTS = (-20, -7, -2, 0, 2, 7)
NORMALS = [(20, z) for z in KNOTS] + [(-z, 20) for z in KNOTS]


def load(name):
    data = (ROOT / name).read_bytes()
    digest = sha256(data).hexdigest()
    assert digest == HASHES[name], f"unexpected digest for {name}"
    return [list(map(int, line.split())) for line in data.splitlines()]


def expand(values):
    """Apply all eight board symmetries, keeping coincident images."""
    table = dict(zip(NORMALS, values, strict=True))
    table.update({(-a, -b): -v for (a, b), v in tuple(table.items())})
    for transpose in (False, True):
        for sx in (1, -1):
            for sy in (1, -1):
                out = []
                for x, y in NORMALS:
                    dx = x if sx == -1 else 0
                    dy = y if sy == -1 else 0
                    a, b = x * sx, y * sy
                    direction = (b, a) if transpose else (a, b)
                    out.append(table[direction] + (dx + dy) * (9 * G // 20))
                yield out


def check_orbit(orbit):
    """Check both generators on the actual multiset used by cross.cpp.

    Each piece runs between consecutive entries of this 24-ray cycle.
    A reflection reverses the cycle. The negated half includes the seams
    A(1) = B(-1) and B(1) = -A(-1).
    """
    rays = NORMALS + [(-x, -y) for x, y in NORMALS]
    original = Counter(map(tuple, orbit))
    for reflect in (True, False):
        perm = [rays.index((-x, y) if reflect else (y, x)) for x, y in rays]
        assert all(perm[i-1] == (j + 1) % 24 for i, j in enumerate(perm))
        moved = Counter()
        for tag in orbit:
            full = tag + [-x for x in tag]
            moved[tuple(full[j] + (9*G*x//20 if reflect else 0)
                        for (x, _), j in zip(NORMALS, perm[:12], strict=True))] += 1
        assert moved == original


def account(images=None):
    lines = load("lines.txt")
    assert len(lines) == 181 and lines == lines[::-1]
    for row in lines:
        assert len(row) == 180 and row == row[::-1] and 0 <= min(row) <= max(row) <= G
    line_cost = 2 * sum(map(sum, lines))
    header, *seeds = load("selectors.txt")
    assert header == [len(seeds)] == [6513]
    selector_cost = 0
    for weight, *values in seeds:
        assert len(values) == 12 and 0 < weight <= G
        orbit = list(expand(values))
        if images is not None:
            check_orbit(orbit)
        for image in orbit:
            assert max(map(abs, image)) <= 22 * G
            selector_cost += weight
            if images is not None:
                print(weight, *image, file=images)
    assert (line_cost, selector_cost) == (65_522_775_876, 9_281_277_632)
    total = line_cost + selector_cost
    assert 75 * PRIMARY - total == 42_196_492 and 75 * CROSS - total == 8_446_492
    return line_cost, selector_cost


def compile_checker(source, exe, sanitize):
    cmd = [os.environ.get("CXX", "g++"), "-O3", "-std=c++17"]
    if sanitize:
        cmd += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    subprocess.run([*cmd, str(ROOT / source), "-o", str(exe)], check=True)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4, choices=range(1, 65), metavar="1..64")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--inputs", action="store_true", help="export costs without checking coverage")
    args = parser.parse_args()
    line_cost, selector_cost = account()
    if args.inputs:
        print("finite", 9, PRIMARY, line_cost, selector_cost)
        print("crosscheck", 9, CROSS, line_cost, selector_cost)
        return
    total = line_cost + selector_cost
    print("Cost", total, "threshold", PRIMARY, "margin", 75 * PRIMARY - total)
    jobs = args.jobs
    with TemporaryDirectory() as folder:
        exe = Path(folder) / "cover"
        compile_checker("cover.cpp", exe, args.sanitize)

        def worker(i):
            reply = subprocess.check_output(
                [exe, ROOT / "lines.txt", ROOT / "selectors.txt", str(i), str(jobs)], text=True
            )
            tag, *nums = reply.split()
            j, step, cells, roots, visited, depth, lines, selectors, threshold = map(int, nums)
            assert tag == "OK" and (j, step) == (i, jobs)
            assert cells == len(range(i, 6400, jobs)) and roots == 6 * cells
            assert 0 <= depth <= 55 and visited > 0
            assert (lines, selectors, threshold) == (line_cost, selector_cost, PRIMARY)
            return cells, roots, visited, depth

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            reports = list(pool.map(worker, range(jobs)))
        cells, roots, boxes, depths = zip(*reports)
        assert sum(cells) == 6400 and sum(roots) == 38400
        print("PASS s(75) = 9. Cells", sum(cells), "roots", sum(roots),
              "checked boxes", sum(boxes), "maximum depth", max(depths))


if __name__ == "__main__":
    main()
