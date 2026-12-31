"""Exact samples for the movable cuts in the two square covering papers.

The profile uses full and shortened blocks. The sharp construction keeps a
tighter width reserve and needs the exact area of a full block. Neither
calculation enumerates a whole covering.
"""

from fractions import Fraction as Q
from math import ceil, floor, isqrt


def slope(v):
    """Rational q and g on g² = 1 + q²."""
    return 2 * v / (1 - v * v), (1 + v * v) / (1 - v * v)


def next_count(p):
    """Floor of 1 / (1 - 1 / sqrt(1+p²)), including exact integer ties."""
    a, b = p.as_integer_ratio()
    c = a * a + b * b
    n = (c + isqrt(c * b * b)) // (a * a)
    # Check both sides of the floor independently, after clearing the root.
    assert n >= 1 and (n - 1) ** 2 * c <= n * n * b * b
    assert n * n * c > (n + 1) ** 2 * b * b
    return n


class Block:
    """Local coordinates of one cut, using the notation of the profile paper."""

    def __init__(self, q, g, z, N, slack):
        assert q > 0 and g > 1 and g * g == 1 + q * q and z > 0
        self.q, self.g, self.z = q, g, z
        self.N, self.W = N, N / g - slack
        h = 1 - 1 / g
        self.r = z * g / h
        self.omega = (g - 1) / self.r
        self.outgoing = q + self.omega
        self.limit = floor(N / self.r)
        self.retired = N + 1 - next_count(self.outgoing)
        assert self.omega == h * h / z and z * self.outgoing < 1
        assert self.limit > 0 and 0 <= N - self.r * self.limit < self.r
        assert 1 <= self.retired <= self.W
        assert g * (self.W + z * g + q + z * q * N) + (g - 1) <= N

    def wall(self, tau):
        return (self.W + self.z * tau) / (1 - self.z * self.q)

    def area(self, M, F):
        """Integrate vertical slices in (x, tau), then compare horizontal slices."""
        z, q, g, W = self.z, self.q, self.g, self.W
        assert 1 <= M <= self.limit and 0 < F <= M - q
        x0 = self.wall(0)
        x1 = (W + z * F) / (1 - z * self.outgoing)
        # A shortened cut bends back to the incoming slope at x = r M.
        if M < self.limit and x1 > self.r * M:
            x1 = self.wall(F + (g - 1) * M)
            assert x1 >= self.r * M
            cap = self.r * M
        else:
            cap = x1
        top = F + self.omega * cap
        assert 0 < x0 <= x1 <= self.N and x1 == self.wall(top) and top <= M * g
        vertical = (F * x1 + self.omega * cap * (x1 - cap / 2)
                    - (1 - z * q) * (x1 - x0) ** 2 / (2 * z))
        base = (W * F + z * F * F / 2) / (1 - z * q)
        above = (top - F) * (self.wall(F) + x1 - cap) / 2
        assert vertical == base + above and vertical <= M * self.N
        if M == self.limit:
            # Formula (C3) retains both sloping-wall denominators.
            triangle = self.omega * (W + z * F) ** 2 / (
                2 * (1 - z * q) * (1 - z * self.outgoing))
            assert vertical == base + triangle
        return vertical

    def rows(self, M, F):
        """Test the row endpoints and upright columns near staircase changes."""
        q, g, r, N = self.q, self.g, self.r, self.N
        assert self.wall(M * g) <= N
        rows = {0, M - 1, M // 2, M // 3, 2 * M // 3}
        for boundary in (1, 2, floor(r * M / 2), floor(r * M)):
            first = ceil(boundary / r)
            rows.update(i for i in (first - 1, first, first + 1) if 0 <= i < M)
        columns = set()
        for i in sorted(rows):
            step = floor(r * i)
            assert 0 <= step < N
            length = (N - step) / g
            # The papers anchor at the wall. Profile.Block starts at the step.
            start = self.wall((i + 1) * g) + q - length
            for side in (0, 1):
                for origin in (start, step):
                    left = origin - side * q / g
                    assert left <= step and left + length >= self.wall((i + side) * g)
            if step:
                for j in {0, step // 2, step - 1}:
                    assert ceil((j + 1) / r) <= i
                    columns.add(j)
        for j in sorted(columns):
            first = ceil((j + 1) / r)
            assert 1 <= first < M and floor(r * (first - 1)) <= j < floor(r * first)
            bottom = first * g + q * j
            offset = q * j + self.omega * (j + 1)
            assert first + offset <= bottom
            assert F + self.outgoing * (j + 1) <= M + offset <= bottom + M - first
        return len(rows), len(columns)

    def profile_charge(self, M, t):
        """The nominal-width correction in Profile.Accounting and Profile.Cuts."""
        N = self.N
        bend = self.r * M
        rebate = self.omega * bend * (N - bend / 2)
        assert rebate == (self.g - 1) * M * N - self.z * self.g ** 2 * M ** 2 / 2
        F = M - self.q
        charge = self.W * F + self.z * F * F / 2 + rebate
        assert M * N <= charge + 1510 * t * M + 50 * t * N

    def reset(self, F, low, high):
        """Test low <= N'/sqrt(1+q'²) - W' <= high without rounding q'."""
        p = self.outgoing
        N1 = self.N + 1 - self.retired
        rise = F + p * self.retired
        W1 = self.W + self.z * rise - self.retired
        assert W1 > 0 and W1 + low > 0
        assert (W1 + low) ** 2 * (1 + p * p) <= N1 ** 2
        assert (W1 + high) ** 2 * (1 + p * p) >= N1 ** 2
        return rise


def profile():
    blocks = rows = columns = resets = 0
    for power in (6, 8, 10, 12):
        q, g = slope(Q(1, 2 * 10 ** power))
        h = 1 - 1 / g
        for ratio in (1, Q(3, 2), Q(37, 20)):
            t = q / ratio
            for factor in (1, 5, isqrt(floor(1 / t))):
                z = t * t / factor
                assert t <= q <= 2 * t and z * z >= t ** 5 and z <= t * t
                for N in (floor(1 / h), ceil(2 / h), floor((3 - 1000 * t) / h)):
                    block = Block(q, g, z, N, 1000 * t)
                    limit = block.limit
                    assert Q(1, 4) <= N * t * t <= 8 and Q(9, 10) <= N * h <= 3
                    assert Q(1, 2) <= limit * z <= 3 and block.outgoing <= 2 * t
                    for M in (1, 2, limit // 5, limit // 2, limit - 1, limit):
                        F = M - 10 * t
                        area = block.area(M, F)
                        u = block.W + z * F
                        v = min(u, block.r * M)
                        lower = block.W * F + z * F * F / 2 + block.omega * v * (u - v / 2)
                        assert lower <= area and M * N - lower <= 1600 * t * (M + N)
                        block.profile_charge(M, t)
                        # The larger height also tests column reach for the shorter cut.
                        nr, nc = block.rows(M, M - q)
                        blocks += 1
                        rows += nr
                        columns += nc
                    # The paper leaves 10t of clearance. Lean leaves q.
                    for clearance in (10 * t, q):
                        block.reset(limit - clearance, 500 * t, 1500 * t)
                    resets += 1
    print(f"Profile: {blocks} blocks, {rows} rows, {columns} columns, "
          f"{resets} full resets at both clearances.")


def sharp():
    blocks = rows = columns = 0
    for k in (10, 12, 14, 16, 18, 20):
        eta = Q(1, 2 ** k)
        for divisor in (3, 4, 7, 15):
            q, g = slope(eta ** 4 / divisor)
            N = floor(1 / (1 - 1 / g))
            for move in (0, Q(1, 8), 1, 2, 4, 6, 7, 8):
                p = q / (1 + move * eta)
                z = p * p / 2
                assert p <= eta ** 4 and eta <= Q(1, 1000)
                assert p <= q <= (1 + 8 * eta) * p
                for slack in (900, 1000, 1100):
                    eps = (2 + slack * eta) * p
                    block = Block(q, g, z, N, eps)
                    M = block.limit
                    F = M - q
                    error = M * N - block.area(M, F)
                    assert abs(error - eps * M) <= 100
                    assert abs(error / (p * M) - 2) <= 1101 * eta
                    nr, nc = block.rows(M, F)
                    assert 0 < block.omega <= 8 * p * p
                    rise = block.reset(F, eps - p ** 3 * block.retired, eps + 6 * p ** 2)
                    assert block.retired <= 2 + 40 / p and 1 / (2 * z) <= rise <= 2 / z
                    blocks += 1
                    rows += nr
                    columns += nc
    print(f"Sharp: {blocks} blocks and resets, {rows} rows, {columns} columns.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the arithmetic checks are enabled.")
    assert next_count(Q(3, 4)) == 5
    profile()
    sharp()
