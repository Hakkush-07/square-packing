"""Exact starting recipes for SquarePacking.TiltedRows.family, quarter and half.

Only the starting intervals are enumerated. The number of iterations of
the repeat step is unrestricted. No floating point arithmetic is used.
"""

from functools import cache
from math import isqrt


# Cotangent m, number N of squares across a row.
WIDTH = dict(enumerate((14, 22, 31, 42, 54, 68, 84, 101, 120, 140, 162, 186,
                        211, 238, 266), 3))

# Numerator, denominator, start, initial cotangents, fixed start, m, period.
TABLE = (
    (1, 4, 47, (3,), 48, 3, 16),
    (3, 10, 65, (3,), 65, 3, 17),
    (1, 3, 76, (3, 4), 77, 3, 17),
    (2, 5, 98, (3, 4), 104, 3, 18),
    (1, 2, 165, (4, 5), 173, 5, 42),
    (3, 5, 255, (5,), 255, 5, 45),
    (2, 3, 356, (5, 6, 7), 368, 7, 81),
    (3, 4, 565, (7,), 565, 7, 87),
    (4, 5, 806, (7, 8), 806, 8, 114),
    (9, 10, 1887, (10, 11, 12), 1908, 10, 184),
    (1, 1, 6095, (15, 16, 17), 6187, 15, 422),
    (1, 4, 68, (4,), 68, 4, 26),
    (1, 2, 175, (4,), 175, 4, 30),
)

# q -> (rows, lower lift index, upper lift index)
QUARTER = {33: (27, 15, 14), 34: (27, 16, 16), 39: (33, 14, 14), 46: (39, 14, 16)}
HALF = {134: (125, 31, 35), 135: (126, 31, 35), 136: (127, 31, 35), 144: (135, 31, 34)}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def multiple(x, M):
    """Floor of x sqrt(M), also for negative x."""
    n = isqrt(x * x * M)
    return n if x >= 0 else -n - (n * n != x * x * M)


def cap(m, i):
    return sum((i - t) // m for t in range(1, WIDTH[m]))


def width_check(m):
    N = WIDTH[m]
    b, M, V = N - 1, m * m + 1, m * N + 1
    # N c >= b and w = V / sqrt(M) < b + 3/5.
    require((m * N)**2 >= b**2 * M and (5 * V)**2 < (5 * b + 3)**2 * M, ("width", m))
    if m in (3, 4):
        bound = 598 if m == 3 else 586
        require((1000 * V)**2 < (1000 * b + bound)**2 * M, ("offset", m))


def period_check(a, d, m, T):
    require(d > 0 and T > 0, "period")
    require((T - 1)**2 * (m * m + 1) <= (m * T)**2, ("row height", m, T))
    require(2 * (T - WIDTH[m]) * d >= a * T, ("repeat gain", m, T))


def gain(m, length, recipe, extra_height=False):
    """Audit the chosen recipe directly, independently of the maximization."""
    q, R, i, j = recipe
    N = WIDTH[m]
    b, M, V = N - 1, m * m + 1, m * N + 1
    require(0 <= q <= length and R >= 1 and min(i, j) >= N, ("indices", recipe))
    # Lifts i/m - N/sqrt(M) are nonnegative. Clear M in R <= room.
    # At ordinary height, m h sqrt(M) = m(V - b sqrt(M)).
    if extra_height:
        require(m == 5, "only the 165 family uses the extra height")
        # h = (121 sqrt(26) - 614) / 5. Width 6 sqrt(26) <= 30 + h.
        require(91**2 * 26 > 464**2 and 121**2 * 26 * 200**2 < (614 * 200 + 597)**2,
                "offset below 0.597")
        slack = V + (121 - R) * M + multiple(5 * q - 614 - i - j, M)
    else:
        slack = (m + 1) * V - R * M + multiple(m * (q - b) - i - j, M)
    require(slack >= 0, ("height", m, recipe))
    return N * R + cap(m, i) + cap(m, j) - b * q


def quarter_recipes(k):
    if k == 47:
        return (34, *QUARTER[34]), (33, *QUARTER[33])
    require(k >= 48, k)
    steps, r = divmod(k - 48, 16)
    bases = ((34, 34), (39, 34), (39, 39), (46, 46))[r // 4]
    return tuple((q + 16 * steps, R + 15 * steps, i, j)
                 for q in bases for R, i, j in [QUARTER[q]])


def half_recipes(k):
    require(k >= 165, k)
    steps, r = divmod(k - 165, 10)
    bases = {0: (135, 134), 1: (136, 135), 9: (144, 136)}.get(r, (136, 136))
    for q in bases:
        R, i, j = HALF[q]
        # One shorter insertion whenever the upper cap resets to 35.
        resets, residue = divmod(35 - j + steps, 5)
        yield q + 10 * steps, R + 10 * steps - resets, i, 35 - residue


def hand_families():
    for m, bases, gains in ((3, QUARTER, (5, 6, 7, 9)), (5, HALF, (41, 42, 43, 45))):
        for (q, recipe), expected in zip(bases.items(), gains, strict=True):
            require(gain(m, q, (q, *recipe), m == 5) == expected, ("base", m, q))
    # Independent check of the ten-step hand proof, including the cap reset.
    for j in range(31, 36):
        dr, dj = (10, -1) if j > 31 else (9, 4)
        require(26 * dr**2 < (50 - dj)**2, "height step")
        require(31 * dr + cap(5, j + dj) - cap(5, j) - 300 >= 3, "gain step")
    # Supply the precise periods used by the two specialized Lean theorems.
    for m, d, start, T, recipes in ((3, 4, 47, 16, quarter_recipes), (5, 2, 165, 42, half_recipes)):
        period_check(1, d, m, T)
        for k in range(start, start + T):
            left, right = recipes(k)
            length = k + 1 - WIDTH[m]
            e = gain(m, length, left, m == 5) + gain(m, length - 1, right, m == 5)
            require(e >= k // d, ("hand period", m, k))
    print("Checked the fixed slopes 1/3 from 47 and 1/5 from 165 with extra height.")
    print("Checked eight strip recipes, both cap transitions and the 16- and 42-board periods.")


@cache
def options(m):
    N = WIDTH[m]
    return [(i, j, cap(m, i) + cap(m, j))
            for i in range(N, N + m) for j in range(i, N + m)]


def best_at(m, q):
    N = WIDTH[m]
    b, M, V = N - 1, m * m + 1, m * N + 1
    result = (0, None)
    for i, j, ends in options(m):
        R = (multiple(m * (q - b) - i - j, M) + (m + 1) * V) // M
        e = N * R + ends - b * q
        if R >= 1 and e > result[0]:
            result = e, (q, R, i, j)
    return result


class Counts:
    """A shorter recipe may be padded by upright rows at unchanged gain."""

    def __init__(self):
        self.values = {m: [(0, None)] for m in WIDTH}

    def strip(self, m, length):
        require(length >= 0, "negative length")
        entries = self.values[m]
        while len(entries) <= length:
            new = best_at(m, len(entries))
            entries.append(new if new[0] > entries[-1][0] else entries[-1])
        return entries[length]

    def joined(self, k, modes, repeat=False):
        best = None
        for m in modes:
            for n in modes:
                q, r = k + 1 - WIDTH[n], k - WIDTH[m]
                if min(q, r) < 0:
                    continue
                a, left = self.strip(m, q)
                b, right = self.strip(n, r)
                if best is None or a + b > best[0]:
                    best = a + b, m, n, left, right
        require(best is not None, ("empty join", k))
        e, m, n, left, right = best
        if repeat:
            require(m == n and left and right, ("repeat pair", k))
        first = gain(m, k + 1 - WIDTH[n], left) if left else 0
        second = gain(n, k - WIDTH[m], right) if right else 0
        require(e == first + second, ("join", k))
        return best


def check():
    for m in WIDTH:
        width_check(m)
    hand_families()
    print("Standard heights h_m (no extra height for the ends):")
    counts = Counts()
    for a, d, K, modes, L, m, T in TABLE:
        require(K <= L and m in modes, "range")
        period_check(a, d, m, T)
        for k in range(K, L + T):
            e, *_ = counts.joined(k, modes if k < L else (m,), k >= L)
            require(e >= k * a // d, ("base", a, d, k))
        print(f"{a}/{d} from {K}, fixed cotangent {m} from {L}, step {T}.")
    # The closed formula below k=47 uses a grid through 34 and gain six thereafter.
    for k in range(35, 47):
        require(gain(3, k, (34, *QUARTER[34])) == 6, ("single strip", k))
    # SmallBoards: at most one slope per board, even for the finite prefix.
    for k in range(1, 512):
        if k <= 36:
            e = 0
        elif k <= 46:
            e = gain(3, k, (34, *QUARTER[34]))
        else:
            e = max(counts.joined(k, (m,))[0] for m in range(3, 7))
        require((30 * k + 9 - 25 * e)**3 < 100**3 * k**2, ("waste", k))
    print("Checked all 511 small boards with at most two orientations.")


if __name__ == "__main__":
    check()
