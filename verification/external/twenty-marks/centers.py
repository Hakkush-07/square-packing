"""Exact polynomial checks and subdivision of the possible centres of a missed cube."""
from collections import Counter
from fractions import Fraction
from math import comb

from inputs import read_inputs


SCALE = 100_000
HALF = SCALE // 2
MIN_MARGIN = 13_000
points, boxes = read_inputs()
bands = [boxes[name] for name in ("A", "B", "C1", "D", "C2")]

# Marks in the nonnegative y,z quadrant. Each specified axis gives a pair
# of marks one unit apart for the two unit-chord tests.
representatives = [
    ((-500, 0, 0), ()),
    ((500, 500, 500), (1,)),
    ((-586, 500, 610), (1,)),
    ((586, 0, 500), (2,)),
    ((-172, 500, 610), (1,)),
    ((500, 620, 0), (0,)),
    ((-500, 620, 0), (0,)),
    ((0, 0, 0), ()),
]
assert set(points) == {
    (x, sy * y, sz * z)
    for (x, y, z), _ in representatives for sy in (-1, 1) for sz in (-1, 1)
}
for mark, axes in representatives:
    for axis in axes:
        partner = list(mark)
        partner[axis] = -partner[axis]
        assert abs(mark[axis]) == 500 and tuple(partner) in points


def classify(box):
    """Return the archived test number, or zero when the box needs subdivision."""
    x, y, z = box
    if x[0] >= -58_600 and x[1] <= -17_200 and y[1] <= HALF and z[0] >= 41_000:
        return 14
    for number, band in enumerate(bands, start=1):
        if all(low >= 100 * lo and high <= 100 * hi
               for (low, high), (lo, hi) in zip(box, band)):
            return number

    for mark, chord_axes in representatives:
        offsets = [max(100 * p - lo, hi - 100 * p) for p, (lo, hi) in zip(mark, box)]
        squared = sum(offset * offset for offset in offsets)
        if squared <= HALF**2:
            return 6

        def within_margin(axis, allowance=0):
            # The tile's wall bound and its universal d_i > .13 are both available.
            lo, hi = box[axis]
            p = 100 * mark[axis]
            return ((hi - p <= MIN_MARGIN - allowance or p >= HALF + allowance)
                    and (p - lo <= MIN_MARGIN - allowance or p <= -HALF - allowance))

        inner = [within_margin(i) for i in range(3)]
        if all(inner):
            return 7
        for i in range(3):
            transverse_sq = squared - offsets[i]**2
            if inner[i] and transverse_sq <= 39_300**2:
                return 8
            if (offsets[i] <= 10_000 or within_margin(i, 10_000)) and transverse_sq <= 43_700**2:
                return 9
            if (offsets[i] <= 8_600 or within_margin(i, 8_600)) and transverse_sq <= 43_100**2:
                return 13
            if offsets[i] <= 30_500 and inner[(i + 1) % 3] and inner[(i + 2) % 3]:
                return 10
            if i in chord_axes and box[i][0] >= -HALF and box[i][1] <= HALF:
                if transverse_sq <= 20_710**2:
                    return 11
                if all(within_margin(j, 8_600) for j in range(3) if j != i):
                    return 12
    return 0


def subdivide(box, totals):
    label = classify(box)
    if label:
        totals[label] += 1
        return
    axis = max(range(3), key=lambda i: box[i][1] - box[i][0])
    lo, hi = box[axis]
    if hi - lo <= 1:
        raise ValueError(f"unresolved centre box: {box}")
    mid = 30_500 if axis == 2 and lo < 30_500 < hi else (lo + hi) // 2
    for half in ((lo, mid), (mid, hi)):
        child = box.copy()
        child[axis] = half
        subdivide(child, totals)


def bernstein(poly, n):
    """Check nonnegativity on each subdivision cell via exact Bernstein coefficients."""
    m = max(i for i, j in poly)
    k = max(j for i, j in poly)
    coefficients = []
    for a in range(n):
        for b in range(n if k else 1):
            # Substitute (a+u)/n and (b+v)/n in the power basis.
            def coefficient(r, s):
                return sum(Fraction(c * comb(i, r) * a**(i-r) * comb(j, s) * b**(j-s), n**(i+j))
                           for (i, j), c in poly.items() if i >= r and j >= s)

            power = {(r, s): coefficient(r, s) for r in range(m + 1) for s in range(k + 1)}
            for i in range(m + 1):
                for j in range(k + 1):
                    value = sum(c * Fraction(comb(i, r) * comb(j, s), comb(m, r) * comb(k, s))
                                for (r, s), c in power.items() if r <= i and s <= j)
                    if value < 0:
                        raise ArithmeticError((a, b, i, j, value))
                    coefficients.append(value)
    print(len(coefficients), "coefficients, minimum", min(coefficients))


if __name__ == "__main__":
    disks = [(214, -2000, 6000, -6000, 1786),
             (126, -1600, 6000, -5600, 1874),
             (138, -1656, 6000, -5656, 1862)]
    for disk in disks:
        bernstein({(i, 0): c for i, c in enumerate(disk)}, 16)
    polynomial = {
        (3, 3): -4, (3, 1): 1, (3, 0): -5, (2, 4): 10, (2, 3): -4,
        (2, 2): 10, (2, 1): 1, (2, 0): 5, (1, 4): 5, (1, 3): -4,
        (1, 2): -10, (1, 1): 1, (0, 4): 5, (0, 3): -4, (0, 1): 1,
    }
    for i in range(4):
        for j in (1, 3):
            polynomial[i, j] -= Fraction(1, 40)
    bernstein(polynomial, 6)
    totals = Counter()
    subdivide([(-SCALE, SCALE), (0, SCALE), (0, SCALE)], totals)
    print("Terminal boxes", sum(totals.values()), totals)
