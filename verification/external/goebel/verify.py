"""Check the rational packings and the finite part of the Göbel comparisons."""

import argparse
import csv
import json
import sys
from collections import defaultdict
from fractions import Fraction as Q
from math import isqrt, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
STAIRS = {688: (13, 18), 861: (14, 21), 1309: (18, 25), 1544: (19, 28),
          1624: (20, 28), 4009: (31, 45), 9465: (48, 69)}


def rectangles(side, pieces, unit_check):
    """Use an integer scale and project actual corners on potential separators."""
    scale = lcm(side.denominator, *(v.denominator for r in pieces for v in r))
    length = int(scale * side)
    occupied = []
    directions = set()
    cells = defaultdict(list)
    count = 0
    for x, y, c, s, w, h in pieces:
        assert type(w) is int and type(h) is int and w > 0 and h > 0
        X, Y, C, S = (int(scale * v) for v in (x, y, c, s))
        assert C*C + S*S == scale*scale
        directions.add(min((C, S), (-S, C), (-C, -S), (S, -C)))
        corners = [(X + i*C - j*S, Y + i*S + j*C)
                   for i in (0, w) for j in (0, h)]
        assert all(0 <= a <= length and 0 <= b <= length for a, b in corners)
        xs, ys = zip(*corners)
        x0, x1, y0, y1 = min(xs), max(xs), min(ys), max(ys)
        for left, right, bottom, top, other, U, V in occupied:
            if left >= x1 or right <= x0 or bottom >= y1 or top <= y0:
                continue
            for u, v in ((C, S), (-S, C), (U, V), (-V, U)):
                a = [u*i + v*j for i, j in corners]
                b = [u*i + v*j for i, j in other]
                if max(a) <= min(b) or max(b) <= min(a):
                    break
            else:
                raise ValueError("overlapping rectangles")
        occupied.append((x0, x1, y0, y1, corners, C, S))
        count += w*h
        if unit_check:
            for i in range(w):
                for j in range(h):
                    # The second test works on doubled tile centres.
                    A = 2*X + (2*i+1)*C - (2*j+1)*S
                    B = 2*Y + (2*i+1)*S + (2*j+1)*C
                    tile(cells, A, B, C, S, length, scale)
    assert (-scale, 0) in directions  # Upright extensions add no direction.
    return count, len(directions)


def tile(cells, a, b, c, s, length, scale):
    """Check unit projections against every possible neighbour, including siblings."""
    radius = abs(c) + abs(s)
    assert radius <= a <= 2*length-radius and radius <= b <= 2*length-radius
    # A centre farther than sqrt(2) cannot intersect. Use cells of side 2.
    i, j = a // (4*scale), b // (4*scale)
    for ix in range(i-1, i+2):
        for iy in range(j-1, j+2):
            for p, q, u, v in cells.get((ix, iy), ()):
                x, y = a-p, b-q
                sep = max(abs(x*c+y*s), abs(y*c-x*s), abs(x*u+y*v), abs(y*u-x*v))
                assert sep >= scale*scale + abs(c*u+s*v) + abs(c*v-s*u)
    cells[i, j].append((a, b, c, s))


def standard(m):
    return m*m - m + 3 + isqrt(2*(m-2)**2)


def example_1544(side):
    """Reconstruct the worked example in the paper, including the joined columns."""
    assert side == Q("39.76389521")
    H, A, t = side-29, Q("3.327949511"), Q(12783049, 80000000)
    c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    band = [(0, 0, 1, 0, 1, 7), (0, H-3, 1, 0, 1, 3), (1, 0, 1, 0, 1, 4),
            (1, H-2, 1, 0, 1, 2), (2, 0, 1, 0, 1, 1)]
    for i, h in enumerate([8, 9] + [11]*23):
        band.append((A+i/c, 0, c, s, 1, h))
    yield from band
    for x, y, u, v, w, h in band:
        yield 29+y, side-x, v, -u, w, h
    yield 0, H, 1, 0, 29, 29
    for j, h in enumerate([13, 13, 12, 12, 12, 11, 11, 11, 10, 10, 7, 5, 2], 1):
        x = side-j
        yield x, max(0, (25-c*(x-A))/s), 1, 0, 1, h


def comparisons(cert):
    with (HERE / "comparison.csv").open(newline="") as f:
        table = list(csv.DictReader(f))
    assert len(table) == len({r["N"] for r in table}) == 24
    assert {"n" + r["N"] for r in table} == {k for k in cert if k.startswith("n")}
    for row in table:
        n = int(row["N"])
        side, count, angles = cert[f"n{n}"]
        m, family = int(side), row["Family"]
        assert count == n and side == Q(row["Exact upper bound"])
        assert angles == int(row["Orientations"])
        if family == "Strip":
            assert n == standard(m)
            base, b = m, 1
        elif family == "Staircase":
            a, b = STAIRS[n]
            assert n == 2*a*(a+1) + b*b
            base = a+1
        elif family == "Longer strip":
            assert n == standard(m)+1 == 1867
            base, b = 2, isqrt(2*(m-2)**2)+2
        else:
            assert family == "Main list" and n == 1453 and row["Other displayed value"]
            assert not row["Family side (rounded)"]
        if family != "Main list":
            # Compare with base + b/sqrt(2), also checking the displayed approximation.
            assert side >= base and 2*(side-base)**2 < b*b
            r = Q(row["Family side (rounded)"]) - base
            eps = Q(1, 10**13)
            assert 2*(r-eps)**2 < b*b < 2*(r+eps)**2
        other = row["Other displayed value"]
        if n == 861:
            # SquareMath lists a smaller packing than our three-orientation example.
            assert Q(other) < side
        elif other:
            assert side < Q(other.removeprefix("<"))
    print(f"Checked {len(table)} bounds. Other catalogue values are inputs.")
    # Further examples obtained by direct comparison or an upright extension.
    for key, a, b, target in [("o12", 15, 21, "30.845140"), ("o39", 21, 29, "42.488224"),
                               ("o44", 22, 32, "45.613060"), ("o47", 23, 32, "46.618919")]:
        side, count, _ = cert[key]
        m = int(Q(target))
        assert Q(target) == side + m - int(side) and m >= int(side)
        assert count - int(side)**2 >= 2*a*(a+1) + b*b - m*m
        assert 2*(Q(target)-a-1)**2 < b*b


def standard_bounds(cert, covered):
    """Check the three finite ranges of Goebel.StripChecks for unextended strips."""
    assert (standard(24), standard(32), standard(36)) == (586, 1037, 1311)
    for m in range(25, 33):
        # The target is m + 1/sqrt(2), with unrestricted orientations.
        assert covered(m, standard(m) - m*m, 1), ("standard", m)
    for m in range(33, 100):
        n = standard(m)
        if m <= 46:
            assert f"n{n}" in cert
        side, count, angles = cert[f"n{n}" if m <= 36 else f"t{m}"]
        assert count >= n and side <= m + Q(702259, 10**6)
        assert angles <= (3 if m < 37 else 2)
        if m >= 52:
            assert side <= m + Q(2, 3)
        if m >= 61:
            assert side <= m + Q(13, 20)
    print("Standard strips: unrestricted at 25–32, three orientations at 33–36,"
          " two at 37–99, including 13/20 from 61.")


def bases():
    """Yield (family, base count, actual integer part, b) for sides below 100.

    The fractional part is frac(b / sqrt(2)). A staircase side exceeds
    b*sqrt(2), so b below 100 covers every possible staircase here.
    """
    for b in range(1, 100):
        q = isqrt(b*b//2)
        for a in (q, q+1):
            k = a+1+q
            if a and k < 100:
                yield "staircase", 2*a*(a+1)+b*b, k, b
    for k in range(2, 100):
        n = standard(k)
        yield "standard", n, k, 1
        b = isqrt(2*(k-2)**2) + 2
        # A longer strip can cross k+1. The catalogue starts at 18.
        if n+1 >= 18:
            yield "longer", n+1, 2+isqrt(b*b//2), b
        else:
            assert n+1 <= (2+isqrt(b*b//2))**2


def cutoffs(cert, rectangle_keys):
    # At k+y a packing of excess e extends to m²+e at m+y. The rectangle
    # certificates include upright tiles, so the angle budget is preserved.
    # The unit-square data are used only for unrestricted comparisons.
    options = [(int(S), S % 1, n-int(S)**2, t if key in rectangle_keys else None)
               for key, (S, n, t) in cert.items()]

    def covered(m, excess, b, limit=None):
        q = isqrt(b*b//2)
        return excess <= 0 or any(
            k <= m and e >= excess and (limit is None or (t is not None and t <= limit))
            and 2*(q+y)**2 < b*b for k, y, e, t in options)

    standard_bounds(cert, covered)
    totals = defaultdict(int)
    direct = {g: set() for g in ("staircase", "standard", "longer")}
    layered, deleted = set(), set()
    for family, count, k, b in bases():
        d = count-k*k
        for m in range(k, 100):
            n = m*m+d
            # Retain the stronger conclusions with restricted angles.
            if family == "staircase":
                if n > 1309:
                    assert covered(m, d, b, 2)
                elif m > k and n > 1300:
                    assert covered(m, d, b, 3)
            elif family == "longer" and n > (202 if k == m else 582):
                assert covered(m, d, b, 2 if n > 1309 else 3)
            elif family == "standard":
                # Cross-check the extension argument independently of the Lean deduction.
                assert n <= standard(m)
                if n > 1037:
                    assert covered(m, d, b, 2 if n > 1311 else 3)
            if d <= 0:
                totals["grid"] += 1
            elif covered(m, d, b):
                totals["witness"] += 1
            else:
                assert n <= 586 and family != "longer", (family, n, k, m, b)
                if family == "staircase":
                    assert n <= (265 if k == m else 362), (n, k, m, b)
                totals["remaining"] += 1
                (direct[family] if m == k else layered).add(n)
                # Cases already beaten remain beaten after any deletion.
                for e in range(1, d):
                    if not covered(m, e, b):
                        deleted.add(m*m+e)

    assert totals == {"grid": 6159, "witness": 10046, "remaining": 49}
    assert direct["staircase"] == {5, 40, 65, 89, 124, 148, 233, 265}
    assert direct["standard"] == {
        5, 10, 27, 38, 52, 67, 104, 125, 149, 174, 201, 231, 296, 331, 369, 408, 493, 586}
    plain = set.union(*direct.values())
    assert layered - plain == {82, 101, 122, 145, 170, 173, 197, 200, 226, 257, 290, 325, 362}
    assert deleted <= plain | layered
    assert len(plain | layered) == 38 and max(plain | layered) == 586
    # Four upright extensions of the 973-square comparison beat (a,b)=(17,25).
    side, n, _ = cert["u973"]
    assert n + 35**2 - 31**2 == 1237 and side+4 == Q("35.666638353929")
    assert 2*(side+4-18)**2 < 25**2
    print("Through integer part 99:", dict(totals))
    for family, counts in direct.items():
        print(f"Remaining {family} counts:", sorted(counts))
    print("Additional counts from layers:", sorted(layered-plain))
    print(f"{len(plain | layered)} distinct counts remain through {max(plain | layered)}. "
          "Deletions add none.")


def main():
    if not __debug__:
        raise SystemExit("Run without -O. Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tiles", action="store_true", help="also check individual tiles")
    args = parser.parse_args()
    cert = {}
    for key, row in json.loads((HERE / "witnesses.json").read_text()).items():
        assert key == row["key"]
        side = Q(row["side"])
        pieces = [(*map(Q, r[:4]), *r[4:]) for r in row["rectangles"]]
        if key == "n1544":
            assert pieces == list(example_1544(side))
        try:
            n, t = rectangles(side, pieces, args.tiles)
            assert n == row["count"] and t == row["angles"] <= 3
        except (AssertionError, ValueError) as error:
            raise ValueError(f"invalid packing {key}") from error
        if key == "o39":
            # Direct two-orientation bound for one square beyond the 42 by 42 grid.
            assert n == 42**2 + 1 and t == 2 and len(pieces) == 49
            assert side == Q(1327757, 31250) < Q(85, 2)
        cert[key] = side, n, t
    # Isolated Python (-I) omits the script directory from the import path.
    sys.path.insert(0, str(HERE))
    import check688
    from unit_squares import verify_units
    rectangle_keys = set(cert)
    units = verify_units()
    units["n688"] = check688.check()
    assert cert.keys().isdisjoint(units)
    cert.update(units)
    print(f"Checked {len(cert)} packings with {sum(n for _, n, _ in cert.values()):,} tiles.")
    comparisons(cert)
    cutoffs(cert, rectangle_keys)


if __name__ == "__main__":
    main()
