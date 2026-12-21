"""Check the uniform six-deletion measure and the four corner obstructions."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

import large
import obstruction

BASE = Path(__file__).resolve().parent
UPSTREAM = BASE / "upstream" / "analytical" / "eighteen"
G = 10**9
CORNER = 999_970_000
SUPPLEMENT = 32_000
REDUCTIONS = (101, 101, 109, 105, 92, 74)


def check_files():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for line in (BASE / "upstream.sha256").read_text().splitlines():
        digest, name = line.split("  ")
        if sha256((BASE / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Upstream checksum mismatch for {name}")


def decode():
    # Decode Vachharajani's line weights by a difference array.
    source = (UPSTREAM / "FundedData.lean").read_text(encoding="utf8")
    blocks = re.findall(r"def chunk[0-9]+\s*:[^=]*=\s*\[([^\]]+)\]", source)
    assert len(blocks) == 72
    seeds = [int(n) for block in blocks for n in block.split(",") if n.strip()]
    assert len(seeds) == 4549
    a = [[0] * 141 for _ in range(141)]
    for code in seeds:
        y, x, size = [(code // (141**i)) % 141 for i in range(3)]
        value = code // 141**3
        assert value > 0 and size and x + size <= 140
        for j in {x, 140 - x - size}:
            for p in {y, 140 - y}:
                a[p][j] += value
                a[p][j + size] -= value
    for row in a:
        for j in range(1, 141):
            row[j] += row[j - 1]
        assert row.pop() == 0
    assert a == a[::-1] and all(row == row[::-1] for row in a)
    assert sum(map(sum, a)) == 92_046_836_362 and min(map(min, a)) >= 0
    for r in range(10):
        assert a[70 + r] == a[70 + (-r) % 10]
        assert all(row[70 + r] == row[79 - r] for row in a)
        assert not any(a[70 + r][70:80])  # No mixed term in the line mass.

    c = [list(map(int, row.split())) for row in (UPSTREAM / "refit.txt").read_text().splitlines()]
    assert len(c) == 68 and all(len(row) == 68 and min(row) >= 0 for row in c)
    for y in range(68):
        for x in range(68):
            if max(x, y) >= 60:
                assert c[y][x] >= a[y if y <= 60 else 70 + y % 10][x if x < 60 else 70 + x % 10]
    return a, c


def indices(k, lines):
    # Fixed ends include grid lines at distance 6, but only intervals starting below 6.
    n = 10 * k
    return [i if i < 60 + lines else i - n + 140 if i >= n - 60 else 70 + i % 10
            for i in range(n + lines)]


def arrays(a, c, w, h):
    cols = indices(w, 0)
    grid = [[a[p][j] for j in cols] for p in indices(h, 1)]
    if c is not None:
        for i in range(68):
            for j in range(68):
                for y in (i, 10 * h - i):
                    for x in (j, 10 * w - 1 - j):
                        grid[y][x] = c[i][j]
    assert grid == grid[::-1] and all(r == r[::-1] for r in grid)
    return grid


def axis15(grid):
    # At a centre-cell vertex, retain only lines present across the cell.
    def part(i, j, dx):
        x = i + dx
        return sum(sum(grid[q][x - 5:x + 5]) for q in range(j - 4, j + 6))

    def width(u):
        return max(0, min(u + 5, 92) - max(u - 5, 58))

    return min(part(i, j, dx) + part(j, i, dy) + width(i + dx) * width(j + dy) * (G // 100)
               for i in range(5, 75) for j in range(5, 75) for dx in (0, 1) for dy in (0, 1))


def corrected(a, c, w, h):
    grid = arrays(a, c, w, h)
    for p in range(70, (h - 7) * 10 + 1, 10):
        for band, d in enumerate(REDUCTIONS):
            j = 5 + 10 * band
            for x in (j, 10 * w - 1 - j):
                assert grid[p][x] == a[70][j] >= d
                grid[p][x] -= d
    return grid


def wall(a):
    horizontal = [row[70:80] for row in a[:61]]
    vertical = [list(col) for col in zip(*(row[:60] for row in a[70:80]))]
    assert all(not any(r) for r in horizontal[59:] + vertical[58:])

    def mass():
        return sum(map(sum, horizontal + vertical))

    # Bottom in [i/10,(i+1)/10]. The ten common lines each give a full
    # period. Every vertical phase occurs at least once.
    def axis(i, u):
        n = i + u
        return (sum(map(sum, horizontal[i + 1:i + 11])) + sum(map(sum, vertical[n:n + 10]))
                + min(10, max(0, n + 10 - 58)) * (G // 10))

    assert tuple(axis(i, 0) - G for i in range(0, 60, 10)) == REDUCTIONS
    assert mass() == 58 * (G // 10) + sum(REDUCTIONS)
    for band, d in enumerate(REDUCTIONS):
        vertical[5 + 10 * band][0] -= d
    assert mass() == 58 * (G // 10) and min(map(min, vertical)) >= 0
    cap = 10 * min(horizontal[58])
    assert cap >= G // 40
    assert all(r == r[::-1] for r in horizontal)
    assert all(r[1:] == r[:0:-1] for r in vertical)
    assert min(axis(i, u) for i in range(60) for u in (0, 1)) == G
    assert [i for i in range(58) if axis(i, 0) == G] == list(range(0, 60, 10))
    print("Wall mass per period", mass(), "axis minimum", G, "cap density", cap)

    # Restrict to three periods. Every tested tile projects into (6,9).
    grid = [[0] * 150 for _ in range(151)]
    for j in range(60, 90):
        for p in range(59):
            grid[p][j] = horizontal[p][j % 10]
    for p in range(60, 91):
        for j in range(58):
            grid[p][j] = vertical[j][p % 10]
    return grid, cap


def accounting(a, c):
    def total(w, h, patch):
        return sum(map(sum, arrays(a, patch, w, h)))

    # Match the fixed ends and full cycles in SixDeletions.Budget.
    rows = [*range(61), *range(71, 80), *range(80, 141)]
    cols = [*range(60), *range(80, 140)]
    period = list(range(70, 80))
    fixed = sum(a[p][j] for p in rows for j in cols)
    dx = sum(a[p][j] for p in rows for j in period)
    dy = sum(a[p][j] for p in period for j in cols)
    assert sum(a[p][j] for p in period for j in period) == 0
    saving = sum(a[y if y <= 60 else 70 + y % 10][x if x < 60 else 70 + x % 10] - c[y][x]
                 for y in range(68) for x in range(68))
    u, v = total(15, 15, c), total(15, 15, None)
    assert v == fixed + 3 * dx + 2 * dy and u == v - 4 * saving
    assert dx + dy - 2 * sum(REDUCTIONS) == 116 * (G // 10)
    assert CORNER + SUPPLEMENT - 2 * sum(REDUCTIONS) >= G

    # Regression checks of the array construction. The proof for arbitrary
    # dimensions uses the fixed ends and the vanishing 10 by 10 intersection.
    for k in (14, 15, 16, 17, 23, 48):
        assert Counter(indices(k, 1)) == Counter(rows + period * (k - 13))
        assert Counter(indices(k, 0)) == Counter(cols + period * (k - 12))
    for w, h in [(14, 14), (14, 15), (15, 14), (15, 15), (18, 20), (23, 14), (14, 31), (31, 33)]:
        assert total(w, h, c) - total(w, h, None) == u - v
        assert total(w, h, c) == u + dx * (w - 15) + dy * (h - 15)
        lines = sum(sum(map(sum, corrected(a, c, m, n))) for m, n in [(w, h), (h, w)])
        assert lines == 2 * u + (dx + dy) * (w + h - 30) - 2 * sum(REDUCTIONS) * (w + h - 26)
        patch = (10 * w - 116) * (10 * h - 116) * (G // 100)
        extra = 4 * 76**2 * (SUPPLEMENT // 100)
        assert G * w * h - lines - patch - extra == 6_258_339_660
    print("Reference horizontal mass", u, "increments", dx, dy)
    return [("horizontal", u, dx, dy), ("fixed", fixed, saving)]


def prepare():
    a, c = decode()
    budget = accounting(a, c)
    probes = obstruction.check(c)
    assert [row[-1] for row in probes] == [
        30_152_017_938, 43_892_902_048, 58_019_461_764, 75_070_849_948
    ]
    grid, cap = wall(a)
    corner = arrays(a, c, 15, 15)
    least = axis15(corner)
    assert least == 999_995_792 and least >= CORNER
    print("Corner reference axis minimum", least, flush=True)
    inputs = [("scale", G), *budget, ("reductions", *REDUCTIONS),
              ("corner", CORNER, SUPPLEMENT), ("cap", cap), *probes]
    return grid, corner, inputs


def tilted(grid, corner, jobs):
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        for name, data in [("C", corner), ("W", grid)]:
            (tmp / name).write_text("".join(" ".join(map(str, row)) + "\n" for row in data))
        large.specialize(UPSTREAM / "check.cpp", tmp / "periodic.cpp")
        large.instrument(tmp / "periodic.cpp", tmp / "wall.cpp")
        large.instrument(UPSTREAM / "refit.cpp", tmp / "refit.cpp")
        for src, exe in [(tmp / "wall.cpp", "large"), (BASE / "small.cpp", "small"),
                         (tmp / "refit.cpp", "corner")]:
            subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-std=c++17", "-I", BASE, "-fsanitize=undefined",
                            "-fno-sanitize-recover=all", src, "-o", tmp / exe], check=True)

        # The two wall programs each check ten x-cells for every y-cell.
        tasks = [[tmp / "corner", tmp / "C"]]
        tasks.extend([tmp / program, tmp / "W", str(i), str(i + 10)]
                     for program in ("large", "small") for i in range(5, 65, 10))

        def run(cmd):
            output = subprocess.check_output(cmd, text=True)
            assert output.startswith("PASS")
            return output

        with ThreadPoolExecutor(jobs) as pool:
            for line in pool.map(run, tasks):
                print(line, end="", flush=True)
    print("PASS all corner and wall checks for integer rectangles with both sides at least 14.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4, help="concurrent angle checks")
    parser.add_argument("--quick", action="store_true", help="omit all tilted poses")
    args = parser.parse_args()
    check_files()
    grid, corner, _ = prepare()
    if args.quick:
        print("INCOMPLETE. All tilted poses omitted.")
    else:
        tilted(grid, corner, args.jobs)
