"""Lower bounds for nonnegative extensions of four prescribed corner measures."""
from itertools import combinations

G = 10**9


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


def obstruction(c, k, r):
    # Keep the inner edge at depth r/10. Segment endpoints carry no atoms.
    n = 10 * k
    assert 2 * r < n

    def value(i, j):
        p, q = min(i, n - i), min(j, n - 1 - j)
        return c[p][q] if p <= r and q < r else 0

    grid = [[value(i, j) for j in range(n)] for i in range(n + 1)]
    frozen = 2 * sum(map(sum, grid))
    m = (k - 1) // 2
    poses = list(probes(k, m))
    assert len(poses) == 4 * m + (k % 2 == 0)
    for tile in poses:
        assert all((0, 0) <= q <= (k - 1, 0) for q in tile)
    for p, t in combinations(poses, 2):
        assert any(delta > (1, 0) for (a, u), (b, v) in zip(p, t)
                   for delta in ((a - b, u - v), (b - a, v - u)))

    def missing(i, j):
        # For the first arm, both lower coordinates approach from above.
        # Include the upper limiting line, exclude the lower one.
        return G - sum(grid[p][q] for a, b in ((10*i, 10*j), (10*j, 10*i))
                       for p in range(a + 1, a + 11) for q in range(b, b + 10))

    arm = [missing(i, m) for i in range(m)]
    center = missing(m, m) if k % 2 == 0 else 0
    assert min(arm + [center]) >= 0
    required = frozen + 4 * sum(arm) + center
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
