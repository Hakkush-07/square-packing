"""Exact block geometry and integer coverage for the half-unit theorem."""

import argparse
import json
import runpy
from fractions import Fraction as Q
from math import floor, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECK = HERE.parent / "verify.py"
rectangles = runpy.run_path(str(CHECK))["rectangles"]
ends_packing = runpy.run_path(str(HERE / "ends.py"))["packing"]
SCALE = 10**10
FIRST = 1948
STOP = 10000  # Goebel.side_half takes over.


def offset(c, s, row):
    n, length, count, lo, hi = row
    return max(n*c + s - (n-1),
               n*s + c + Q(lo+hi, SCALE) + (count-1)/c - length)


def grid(x, y, w, h):
    assert w >= 0 and h >= 0
    if w and h:
        yield x, y, 1, 0, w, h


def strip(c, s, h, row, target):
    n, length, count, lo, hi = row
    assert 0 < length <= target and count > 0 and n > 1
    u, v = Q(lo, SCALE), Q(hi, SCALE)
    width = n*c + s
    for r in range(count):
        yield s, u + r/c, c, s, n, 1
    for t in range(1, n):
        rise = (n*c - t)*s/c
        lower, upper = floor(u + rise), floor(v + rise)
        yield from grid(width-t, 0, 1, lower)
        yield from grid(t-1, length+h-upper, 1, upper)
    yield from grid(0, length+h, n-1, target-length)


def packing(recipe):
    p, first, *rest = recipe
    t = Q(p, SCALE)
    c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    assert 0 < s < c and c*c+s*s == 1
    h = max(offset(c, s, row) for row in recipe[1:])
    assert 0 < h < 1
    b, q = first[0]-1, first[1]
    if not rest:
        k = max(b, q)
        pieces = list(strip(c, s, h, first, k))
        pieces.extend(grid(b+h, 0, k-b, k))
    else:
        second, = rest
        d, r = second[0]-1, second[1]
        k = max(q+d, r+b+1)
        pieces = list(strip(c, s, h, first, k-d))
        for x, y, u, v, w, z in strip(c, s, h, second, k-b-1):
            pieces.append((b+1+y, k+h-x, v, -u, w, z))
        pieces.extend(grid(b+h, 0, k-b, k-d))
        pieces.extend(grid(0, k-d+h, b+1, d))
    return k, h, pieces


def checked_bases(tiles):
    bases = []
    for name, assemble in [("strips", packing), ("ends", ends_packing)]:
        for recipe in json.loads((HERE / (name + ".json")).read_text()):
            k, h, pieces = assemble(recipe)
            n, angles = rectangles(k+h, pieces, tiles)
            assert isinstance(k, int) and k >= 0 and 0 <= h < 1
            assert angles == 2 and n > k*k
            bases.append((k, h, n-k*k))
    return bases


def check(tiles=False):
    bases = checked_bases(tiles)
    # The two worked examples use different layouts on the same grid.
    first = Q("44.63615289")
    shown = Q("44.64748009")
    assert any(m == 44 and e == 12 and m+h < first for m, h, e in bases)
    assert any(m == 44 and e == 14 and m+h == shown for m, h, e in bases)
    assert (first-Q(1, 2))**2 < 1948 < (shown-Q(1, 2))**2 < 1949
    grid, extra = 0, 0
    for n in range(FIRST, STOP):
        k = isqrt(n)
        if n == k*k or (2*k+1)**2 < 4*n:
            grid += 1
            continue
        # Every upright border increments k with the same offset and excess.
        assert any(m <= k and n-k*k <= gain and (k+h-Q(1, 2))**2 < n
                   for m, h, gain in bases), (n, k, n-k*k)
        extra += 1
    assert (len(bases), grid, extra) == (150, 4059, 3993)
    print(f"{len(bases)} rational layouts, {grid} grids, {extra} strip cases. "
          f"All {STOP-FIRST} counts from {FIRST} through {STOP-1} pass.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tiles", action="store_true", help="Also expand and check every tile.")
    check(parser.parse_args().tiles)
