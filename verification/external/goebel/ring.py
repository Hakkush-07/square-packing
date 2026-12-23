"""Exact check of the 668-tile packing with 108 prescribed positions.

A pair (a, b) denotes (a + b sqrt(2))/2. The CSV and all tests below use
this basis. Floating-point coordinates are used only by figures.py.
"""

import argparse
import csv
import io
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

SIDE = (30, 16)
GOBEL = (28, 18)
CERTIFICATE = Path(__file__).resolve().parent / "data" / "centers668.csv"


def minus(x, y):
    return x[0] - y[0], x[1] - y[1]


def ge(x, y):
    """Compare in Q(sqrt(2)), squaring only for opposite signs."""
    p, q = minus(x, y)
    if p * q >= 0:
        return p + q >= 0
    return p*p >= 2*q*q if p > 0 else p*p <= 2*q*q


def distance(x, y):
    return minus(x, y) if ge(x, y) else minus(y, x)


def tiles(original=False):
    """Reflect the lower left staircase and centre the grid of diamonds."""
    side = GOBEL if original else SIDE
    for i in range(1, 14):
        for j in range(1, 14):
            if i+j > 14 and (original or i+j != 15 or min(i, j) < 2):
                continue
            kind = "stair" if i+j == 13 else ("corner" if i+j < 13 else "ring")
            u, v = (2*i-1, 0), (2*j-1, 0)
            for x in (u, minus(side, u)):
                for y in (v, minus(side, v)):
                    yield x, y, 0, kind
    a, b = side[0] // 2, side[1] // 2
    for i in range(2*b):
        for j in range(2*b):
            u, v = 2*i+1-2*b, 2*j+1-2*b  # Twice the signed offsets in the core frame.
            edge = max(abs(u), abs(v))
            kind = "rim" if edge == 15 else ("interior" if edge < 15 else "ring")
            yield (a, b+(u+v)//2), (a, b+(u-v)//2), 45, kind


def prescribed(side):
    """Construct the target set independently from the front and rim equations."""
    for k in range(1, 13):
        u, v = (2*k-1, 0), (25-2*k, 0)
        for x in (u, minus(side, u)):
            for y in (v, minus(side, v)):
                yield x, y, 0, "stair"
    # Rotate the side at local U = 15/2 around the board centre four times.
    a, b = side[0] // 2, side[1] // 2
    for k in range(15):
        dx, dy = k, 15-k
        for _ in range(4):
            yield (a, b+dx), (a, b+dy), 45, "rim"
            dx, dy = -dy, dx


def check(layout, original=False):
    side = GOBEL if original else SIDE
    groups = Counter(tile[-1] for tile in layout)
    if groups != Counter(stair=48, corner=264, ring=120 if original else 100, rim=60, interior=196):
        raise ValueError(groups)
    target = set(prescribed(side))
    if len(target) != 108 or target != {tile for tile in layout if tile[-1] in ("stair", "rim")}:
        raise ValueError("prescribed positions")
    for x, y, angle, _ in layout:
        if angle not in (0, 45):
            raise ValueError("angle", angle)
        radius = (1, 0) if angle == 0 else (0, 1)
        if not all(ge(v, radius) for v in (x, y, minus(side, x), minus(side, y))):
            raise ValueError("wall", x, y, angle)
    pairs = 0
    for i, j in combinations(range(len(layout)), 2):
        x, y, t, _ = layout[i]
        u, v, s, _ = layout[j]
        dx, dy = distance(x, u), distance(y, v)
        # A diagonal axis gives maximum absolute projection (dx+dy)/sqrt(2).
        total = dx[0]+dy[0], dx[1]+dy[1]
        if t+s == 0:
            separate = ge(dx, (2, 0)) or ge(dy, (2, 0))
        elif t+s == 90:
            separate = ge(total, (0, 2))
        else:
            separate = ge(dx, (1, 1)) or ge(dy, (1, 1)) or ge(total, (2, 1))
        if not separate:
            raise ValueError("overlap", i, j)
        pairs += 1
    print(f"Checked {len(layout)} squares, {pairs:,} pairs, all walls and 108 positions.",
          file=sys.stderr)


def coordinates(layout):
    output = io.StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(["x_a", "x_b", "y_a", "y_b", "angle_degrees", "region"])
    writer.writerows((*x, *y, t, kind) for x, y, t, kind in layout)
    return output.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", action="store_true", help="write regenerated coordinates to stdout")
    args = parser.parse_args()
    if ge(SIDE, GOBEL):
        raise ValueError("side comparison")
    check(list(tiles(original=True)), original=True)
    layout = list(tiles())
    check(layout)
    data = coordinates(layout)
    if args.csv:
        sys.stdout.write(data)
    elif CERTIFICATE.read_text(encoding="ascii") != data:
        raise SystemExit("The 668-square CSV disagrees with the construction.")
    print("Exact side 15 + 8 sqrt(2) < 14 + 9 sqrt(2).", file=sys.stderr)


if __name__ == "__main__":
    main()
