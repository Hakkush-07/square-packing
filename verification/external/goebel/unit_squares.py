"""Exact checks for the four-block construction and the comparison layouts."""

import csv
import json
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"
P = 10**15
F = 651401 * 10**9
L = 36*P + F


def blocks():
    data = json.loads((DATA / "blocks.json").read_text())
    assert data["scale"] == P
    # Reflect B in y=x. This negates the angle modulo a quarter turn.
    return data["A"], [(y, x, -t) for x, y, t in data["B"]]


def compose(a, b):
    """Yield the labelled centres and half-angle tangents at scale P."""
    for x, y, t in a:
        yield "A", x, 25*P+y, t
    for x, y, t in b:
        yield "B", 24*P+x, y, t
    for i in range(24):
        for j in range(25):
            yield "C", i*P+P//2, j*P+P//2, 0
    for i in range(21, 36):
        for j in range(25, 36):
            yield "D", i*P+P//2+F, j*P+P//2+F, 0


def check_box(tiles, width, height, count):
    """Compare the centre projections for every pair, clearing denominators."""
    assert len(tiles) == count
    decoded = []
    angles = set()
    for x, y, t in tiles:
        assert all(type(z) is int for z in (x, y, t))
        a, b, d = P*P-t*t, 2*P*t, P*P+t*t
        # All supplied angles lie strictly between -45 and 45 degrees.
        assert a*a+b*b == d*d and abs(b) < a
        angles.add(t)
        assert 2*d*min(x, y, width-x, height-y) >= P*(abs(a)+abs(b))
        decoded.append((x, y, a, b, d))
    for (x, y, a, b, d), (X, Y, A, B, D) in combinations(decoded, 2):
        u, v = x-X, y-Y
        # Both pairs of axes give the same sum of projection radii.
        radii = P*(d*D + abs(a*A+b*B) + abs(a*B-b*A))
        first = D*max(abs(u*a+v*b), abs(u*b-v*a))
        second = d*max(abs(u*A+v*B), abs(u*B-v*A))
        if 2*max(first, second) < radii:
            raise ValueError(f"Overlapping tiles at {(x, y)} and {(X, Y)}")
    return len(angles)


def vertices(x, y, t):
    """Recover the four counterclockwise vertices from an unscaled CSV row."""
    c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    a, b = (c-s)/2, (s+c)/2
    corners = [(x+a, y+b), (x-b, y+a), (x-a, y-b), (x+b, y-a)]
    for i in range(4):
        assert sum((u-v)**2 for u, v in zip(corners[i], corners[i-1])) == 1
    return corners


def separates(a, b):
    for i in range(4):
        x, y = a[i-1]
        dx, dy = a[i][0]-x, a[i][1]-y
        if all(dx*(v-y) <= dy*(u-x) for u, v in b):
            return True
    return False


def check_csv(expected):
    """Independent vertex test plus exact correspondence to the block recipe."""
    boxes = []
    with (DATA / "packing.csv").open(newline="") as f:
        for i, row in enumerate(csv.DictReader(f)):
            x, y, t = (Q(row[k]) for k in ("x", "y", "half_tangent"))
            assert int(row["id"]) == i+1
            assert (row["block"], x*P, y*P, t*P) == expected[i]
            p = vertices(x, y, t)
            xs, ys = zip(*p)
            assert 0 <= min(xs+ys) and max(xs+ys) <= Q("36.651401")
            boxes.append((min(xs), max(xs), min(ys), max(ys), p))
    assert len(boxes) == 1309
    for (x, X, y, Y, a), (u, U, v, V, b) in combinations(boxes, 2):
        if X <= u or U <= x or Y <= v or V <= y:
            continue
        assert separates(a, b) or separates(b, a)


def verify_units():
    """Return only checked comparison inputs. No search data are needed."""
    a, b = blocks()
    check_box(a, 21*P+F, 11*P+F, 237)
    check_box(b, 12*P+F, 25*P+F, 307)
    full = list(compose(a, b))
    angles = check_box([t[1:] for t in full], L, L, 1309)
    check_csv(full)
    assert Q(L, P) == Q("36.651401") and 2*(L-19*P)**2 < 625*P*P
    print("1,309 squares: both blocks, 856,086 pairs and the separate CSV vertex test passed.")
    cert = {"n1309": (Q(L, P), 1309, angles)}
    units = json.loads((DATA / "units.json").read_text())
    with (DATA / "credits.csv").open(newline="") as f:
        credited = [int(r["n"]) for r in csv.DictReader(f)]
    assert len(units) == 38 and credited == [972] + [r[0] for r in units]
    for n, width, tiles in units:
        assert type(width) is int and type(n) is int and f"u{n}" not in cert
        cert[f"u{n}"] = Q(width, P), n, check_box(tiles, width, width, n)
    return cert
