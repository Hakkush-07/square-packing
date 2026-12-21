"""Recompute the eight finite budgets. The full replay supplies fresh C++ output."""

from fractions import Fraction
from itertools import accumulate, combinations
from math import isqrt
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable Python assertions.")

BASE = Path(__file__).resolve().parent
DATA = BASE / "data"
G = 997_920_000
H = G // 2
COUNTS = tuple(k*k - 7 for k in range(7, 15))


def numbers(path):
    return [list(map(int, line.split())) for line in path.read_text().splitlines()]


def field(n):
    """Read one quadrant. Count the middle ordinary line just once per orientation."""
    head, *rows = numbers(DATA / f"{n}.txt")
    k = isqrt(n + 7)
    if k <= 10:
        side, r, m, edge, target = head
        knots = rows.pop(0)
        assert (k-1)*G < edge < k*G and m == len(knots)-1 and m % 2 == 0
        assert knots[0] == 0 and knots[-1] == edge
        assert all(x < y for x, y in zip(knots, knots[1:]))
        assert all(x+y == edge for x, y in zip(knots, reversed(knots)))
        # Nonuniform rows store densities. Keep the common denominator G.
        widths = [y-x for x, y in zip(knots, knots[1:])]
    else:
        side, r, zero, target = head
        assert zero == 0 and r == (28 if k == 14 else 32)
        edge, m = k*G, k*r
        knots = [i*(G//r) for i in range(m+1)]
        # Uniform rows store the weight of a full segment.
        widths = [G]*m
    assert side == k and 0 < target <= G and 0 < r and G % r == 0
    c = m//2
    ordinary, shifted = rows[:c], rows[c:]
    assert len(ordinary) == c

    def row_mass(weights):
        # On the nonuniform mesh even a shifted row stores densities.
        assert len(weights) == c and 0 <= min(weights) <= max(weights) <= (100*G if k <= 10 else G)
        return sum(w*d for w, d in zip(weights, widths))

    mass = 0
    for i, row in enumerate(ordinary, 1):
        mass += (4 if i == c else 8)*row_mass(row)
    if k in (10, 11, 12):
        rays, count, *special = shifted
        assert rays == ([2, 1, 2] if k == 12 else [3, 1, 2, 8])
        expected = {10: 124, 11: 495, 12: 253}[k]
        assert count == [len(special)] == [expected]
        for height, *values in special:
            offsets, weights = values[:2*rays[0]], values[2*rays[0]:]
            assert 1 <= height <= c and offsets[0] == offsets[1]
            assert max(map(abs, offsets)) <= G
            mass += 8*row_mass(weights)
    elif k == 13:
        count, *special = shifted
        assert count == [4] and len(special) == count[0]*6
        for shift, *weights in special:
            assert 0 < abs(shift) <= H
            mass += 8*row_mass(weights)
    else:
        assert not shifted
    cuts = sorted({p for x in knots for p in (x-H, x+H) if H <= p <= edge//2} | {edge//2})
    assert cuts[0] == H and cuts[-1] == edge//2
    return r, edge, target, (mass+G-1)//G, ordinary, cuts


def segments(n):
    """Generate Lines.seg in length ticks, with density per physical unit.

    The index in this stream is the tag. Knots are (m,A_m,B_m) in ticks.
    Transposed tags read directions in the transposed frame.
    """
    head, *rows = numbers(DATA / f"{n}.txt")
    k, r = head[:2]
    if k <= 10:
        grid = rows.pop(0)
    else:
        grid = [i*(G//r) for i in range(k*r+1)]
    c, edge = len(grid)//2, grid[-1]
    data = [(grid[i], (), weights) for i, weights in enumerate(rows[:c], 1)]
    if k in (10,11,12):
        rays = rows[c][1:]
        for i,*values in rows[c+2:]:
            shifts = tuple((m,values[2*j],values[2*j+1]) for j,m in enumerate(rays))
            data.append((grid[i],shifts,values[2*len(rays):]))
    if k == 13:
        for i,(shift,*weights) in enumerate(rows[c+1:]):
            data.append(((1+i//4)*G,((1,shift,shift),),weights))
    for y,shifts,weights in data:
        for sign in (1,-1):
            if sign < 0 and not shifts and 2*y == edge:
                continue
            h = y if sign > 0 else edge-y
            knots = tuple((m,sign*a,sign*b) for m,a,b in shifts)
            for j,weight in enumerate(weights+weights[::-1]):
                if weight:
                    for vertical in (False,True):
                        yield grid[j],grid[j+1],h,vertical,weight*(1 if k <= 10 else r),knots
    if n in (42,57,74,137,162):
        for x,y,w in numbers(DATA / f"{n}.pts"):
            for a,b in ((x,y),(y,x)):
                for u in (a,edge-a):
                    for v in (b,edge-b):
                        yield u-1,u+1,v,False,w*H,()


def check_segments():
    count = 0
    for n in COUNTS:
        _, edge, _, base, _, cuts = field(n)
        # The five positive bands are closed, with zero used only as a
        # limit. The shorter nonuniform cut is chosen before subdivision.
        width = min(b-a for a,b in zip(cuts,cuts[1:]))
        step = G//(32 if n <= 93 else 64)
        if n <= 93:
            while step >= width:
                step //= 2
        # At tilt t the two end strips can each take up to t/2.
        # For 189, cross.cpp uses 1/64 and verify.cpp uses 1/32.
        for first in ((step, G//32) if n == 189 else (step,)):
            assert 0 < first < G//8 and first <= width
        if n == 93:
            assert step == G//128
        mass = 0
        for a,b,h,vertical,rho,shifts in segments(n):
            assert a < b and rho > 0 and 0 <= h <= edge
            if shifts:
                assert shifts[0][1] == shifts[0][2]
                assert all(G % m == 0 and G//m in (G,G//2,G//8) for m,_,_ in shifts)
            mass += (b-a)*rho
            count += 1
        correction = int((BASE/"inputs.txt").read_text().splitlines()[COUNTS.index(n)].split()[5])
        assert (mass+G-1)//G == base+correction
    return count


def deficits(log, header, size, bands, target):
    """One PAY amount is an upper bound for a whole center cell and tilt band."""
    assert log[:2] == header
    amounts = {}
    for record in log[2:-1]:
        label, i, j, band, d, x, y, t = record.split()
        i, j, band, d = map(int, (i, j, band, d))
        assert label == "PAY" and 0 <= i < size and 0 <= j < size and 0 <= band < bands
        assert 0 < d <= target and (i, j, band) not in amounts
        amounts[i, j, band] = d
    end = log[-1].split()
    assert end[::2] == ["DONE", "roots", "nodes", "depth", "target", "loose"]
    m, roots, nodes, depth, t, debt = map(int, end[1::2])
    assert (m, roots, t, debt) == (size, size*size*bands, target, sum(amounts.values()))
    return amounts


def disks(n, edge, cuts, amounts):
    """Each disk has radius one length tick. Use the farthest corner of each cell."""
    points = []
    for x, y, w in numbers(DATA / f"{n}.pts"):
        assert w > 0
        for a, b in [(x, y), (y, x)]:
            for u in (a, edge-a):
                for v in (b, edge-b):
                    points.append((u, v, w))
    for (i, j, band), d in amounts.items():
        def covers(x, y):
            dx = max(abs(x-cuts[i]), abs(x-cuts[i+1]))
            dy = max(abs(y-cuts[j]), abs(y-cuts[j+1]))
            return dx*dx + dy*dy <= (H-1)**2

        assert sum(w for x, y, w in points if covers(x, y)) >= d, (i, j, band)
    return sum(w for _, _, w in points)


def axis189(ordinary, r, target, cost):
    """Independently bound all aligned tiles by two-dimensional prefix sums."""
    rows = [[0]*(7*r)] + ordinary
    m = 14*r
    prefix = [[0]*(m+1)]
    for row in rows + rows[-2::-1]:
        full = row + row[::-1]
        prefix.append([a+b for a, b in zip(prefix[-1], accumulate(full, initial=0))])
    assert 2*prefix[-1][-1] == cost

    def mass(i, j):
        # r segments on each of the r common lines at heights j+1 through j+r.
        j += 1
        return prefix[j+r][i+r]-prefix[j+r][i]-prefix[j][i+r]+prefix[j][i]

    minimum = min(min(mass(i, j), mass(i+1, j)) + min(mass(j, i), mass(j+1, i))
                  for i in range(m-r) for j in range(m-r))
    assert minimum == 997996666 and minimum >= target


def compensate(ordinary, amounts, log, header):
    """Check the side-eleven requests against every compatible pair of cells."""
    step, edge = G//32, 11*G

    def weight(segment):
        x, X, y, Y = segment
        assert 0 <= x <= X <= edge//2 and 0 <= y <= Y <= edge//2
        assert (x == X) != (y == Y)
        if x == X:
            x, X, y, Y = y, Y, x, X
        assert y == Y and y % step == 0 and y > 0
        return sum(max(0, min(X, (j+1)*step)-max(x, j*step))*w
                   for j, w in enumerate(ordinary[y//step-1]))//step

    def cell(key):
        i, j, _ = key
        return (16+i)*step, (17+i)*step, (16+j)*step, (17+j)*step

    def image(box, g):
        x, X, y, Y = box
        if g & 1:
            x, X, y, Y = y, Y, x, X
        if g & 2:
            x, X = edge-X, edge-x
        if g & 4:
            y, Y = edge-Y, edge-y
        return x, X, y, Y

    def min2(a, b):
        return sum(max(0, a[j]-b[j+1], b[j]-a[j+1])**2 for j in (0, 2))

    def max2(a, b):
        return sum(max(abs(a[j]-b[j+1]), abs(a[j+1]-b[j]))**2 for j in (0, 2))

    assert log[:2] == header and log[-1] == "COMPLETE"
    marks = {}
    for record in log[2:-1]:
        label, *values = record.split()
        if label == "CHECK":
            continue
        assert label == "MARK"
        i, j, band, x, X, y, Y, w, excess = map(int, values)
        key, segment = (i, j, band), (x, X, y, Y)
        assert key not in marks and key in amounts
        assert weight(segment) == w and w >= amounts[key] and excess >= amounts[key]
        marks[key] = segment, excess
    assert len(amounts) == 20 and len(marks) == 12

    # Each oriented cell makes at most one request. Disjoint segments prevent
    # double use of empty weight. A common paying tile has diameter sqrt(2).
    vertices = []
    for key, (segment, excess) in marks.items():
        for g in range(8):
            box = image(cell(key), g)
            assert max2(box, box) < G*G
            vertices.append((box, image(segment, g), amounts[key], excess))
    adjacent = [set() for _ in vertices]
    for i, j in combinations(range(len(vertices)), 2):
        a, p, d, e = vertices[i]
        b, q, f, h = vertices[j]
        if max2(a, b) < G*G:
            continue
        assert min2(p, q) > 0
        if min2(p, q) <= 2*G*G:
            adjacent[i].add(j)
            adjacent[j].add(i)
            assert d+f <= max(e, h)
    assert len(vertices) == 96 and sum(map(len, adjacent)) == 216
    for neighbors in adjacent:
        assert all(neighbors.isdisjoint(adjacent[j]) for j in neighbors)

    # At most one center from each group. Transpose (24,30,4) within the
    # group, then take four reflections instead of budgeting all eight images.
    groups = [
        (range(8), [((24, 126, 4), 0), ((37, 100, 4), 0), ((129, 33, 2), 1)]),
        (range(8), [((91, 65, 1), 0), ((62, 97, 2), 1)]),
        (range(0, 8, 2), [((24, 30, 4), 0), ((24, 30, 4), 1)]),
        (range(8), [((28, 89, 4), 0)]),
        (range(8), [((95, 127, 1), 0)]),
    ]
    remaining = {(key, g) for key in amounts if key not in marks for g in range(8)}
    caps = []
    for symmetries, group in groups:
        for g in symmetries:
            boxes = []
            for key, transpose in group:
                q = g ^ transpose
                remaining.remove((key, q))
                boxes.append(image(cell(key), q))
            assert all(max2(a, b) < G*G for a in boxes for b in boxes)
            caps.append(max(amounts[key] for key, _ in group))
    assert not remaining
    assert caps == [229420]*8 + [41102]*8 + [13604]*4 + [2406]*8 + [46202]*8
    assert sum(caps) == 2_607_456
    return sum(caps)


def check(n, directory):
    def read(name):
        return (directory / f"{name}.txt").read_text().splitlines()

    r, edge, target, cost, ordinary, cuts = field(n)
    header = [f"integer slack {n*target-cost}", f"TABLE {r} side {edge} scale {G} cost {cost}"]
    log = read(n)
    if n == 189:
        assert log[0] == f"Side 14 resolution {r} total {cost} target {target} slack {n*target-cost}"
        assert log[1] == "Minimum axis bound 997996666"
        assert log[-1].startswith("PASS side 14 roots 165620 ") and log[-1].endswith(" failures 0")
        axis189(ordinary, r, target, cost)
        log = read("189-cross")
    # The sixth case, when present, is an aligned tile.
    bands = 6 if n in (42, 57, 74, 189) else 5
    amounts = deficits(log, header, len(cuts)-1, bands, target)
    extra = residual = 0
    if n == 114:
        residual = compensate(ordinary, amounts, read("114-local"), header)
    elif n in (93, 189):
        assert not amounts
    else:
        extra = disks(n, edge, cuts, amounts)
    assert cost+extra+residual < n*target
    side = Fraction(edge, G)
    return f"{n} {side.numerator} {side.denominator} {target} {cost} {extra} {residual}"


def main():
    if sys.argv[1:] == ["--inputs"]:
        # Reference logs suffice for comparing the constants, never for a replay.
        for n in COUNTS:
            print(check(n, BASE / "reference"))
        return
    if len(sys.argv) != 3 or int(sys.argv[1]) not in COUNTS:
        raise SystemExit("Usage: check.py --inputs | COUNT FRESH_LOG_DIRECTORY")
    n = int(sys.argv[1])
    row = check(n, Path(sys.argv[2]))
    assert row == (BASE / "inputs.txt").read_text().splitlines()[COUNTS.index(n)]
    print("PASS", row)


if __name__ == "__main__":
    main()
