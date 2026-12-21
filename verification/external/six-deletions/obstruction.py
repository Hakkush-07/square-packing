"""Lower bounds for nonnegative extensions of four prescribed corner measures."""
from itertools import combinations

G = 10**9
DEN = 1000  # positive endpoint d = 1/DEN in ProbeRow.Checks


def probes(k, m):
    # Each coordinate (a, b) represents a + b*epsilon for small positive epsilon.
    def turn(square):
        (x, u), (y, v) = square
        return (k - 1 - y, -v), (x, u)

    for i in range(m):
        tile = ((i, i + 1), (m, m + 1))
        for _ in range(4):
            yield tile
            tile = turn(tile)
    if k % 2 == 0:
        yield ((m, m + 1), (m, m + 1))


def limits(grid, k, poses):
    """Evaluate the two endpoints of each affine coordinate, in units of d."""
    def ends(coord):
        a, v = coord
        return a * DEN, a * DEN + v

    def before(x, y):
        a, b = ends(x)
        c, d = ends(y)
        return a + DEN <= c and b + DEN < d

    for p, t in combinations(poses, 2):
        assert any(before(x, y) or before(y, x) for x, y in zip(p, t))

    def normal(coord):
        a, b = ends(coord)
        assert 0 <= min(a, b) <= max(a, b) <= DEN * (k - 1)
        for p in range(10 * k + 1):
            h = p * (DEN // 10)
            if b <= h <= b + DEN:
                assert a <= h <= a + DEN
                yield p
            else:
                assert (h <= a and h < b) or (a + DEN <= h and b + DEN < h)

    def charge(x, y):
        a = 10 * x[0]
        lengths = [max(0, min(1, a + 10 - j) - max(0, a - j)) for j in range(10 * k)]
        return sum(grid[p][j] * length for p in normal(y) for j, length in enumerate(lengths))

    return [G - charge(x, y) - charge(y, x) for x, y in poses]


def frozen_grid(c, k, r):
    # Keep the inner edge at depth r/10. Segment endpoints carry no atoms.
    n = 10 * k
    assert 2 * r < n

    def value(i, j):
        p, q = min(i, n - i), min(j, n - 1 - j)
        return c[p][q] if p <= r and q < r else 0

    return [[value(i, j) for j in range(n)] for i in range(n + 1)]


def obstruction(c, k, r):
    grid = frozen_grid(c, k, r)
    frozen = 2 * sum(map(sum, grid))
    m = (k - 1) // 2
    poses = list(probes(k, m))
    assert len(poses) == 4 * m + (k % 2 == 0)
    deficits = limits(grid, k, poses)
    arm = deficits[:4*m:4]
    center = deficits[-1] if k % 2 == 0 else 0
    assert deficits[:4*m] == [amount for amount in arm for _ in range(4)]
    assert min(arm + [center]) >= 0
    required = frozen + sum(deficits)
    assert required > (k * k - 6) * G
    if k == 2 * m + 1 and r == 10 * m:
        # At odd sides the four arms use exactly four inner edges.
        assert required == (4 * m * G + 8 * sum(sum(row[:r]) for row in c[:r])
                            + 4 * sum(c[r][:r]))
    print("k", k, "r", r, "frozen", frozen, "arm deficits", arm, "middle", center,
          "necessary total", required, flush=True)
    return ("probes", k, r, frozen, *arm, center, required)


def check(c):
    return [obstruction(c, k, r) for k, r in [(6, 28), (7, 30), (8, 39), (9, 40)]]
