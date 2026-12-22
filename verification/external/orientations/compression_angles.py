#!/usr/bin/env python3
"""Exact finite checks for How many orientations does strict compression need?

Outer bands, end columns and row positions use rational arithmetic. The wall
uses one quadratic extension, since sec(alpha) is rational. For each wall we
cover the whole incoming width interval by checking both possible row counts.
Column and middle-row samples are deterministic. These checks do not establish
the existence and asymptotic cost of the full packings.
"""

from fractions import Fraction as F
from math import ceil, floor, isqrt
from random import Random

T = Random(739)
if not __debug__:
    raise RuntimeError("Run the checks with assertions enabled.")
stat = {}


def tick(k, n=1):
    stat[k] = stat.get(k, 0) + n


def root(t):
    """Return sqrt(t) with rational arithmetic in Q(sqrt(D)), D integral."""
    D = t.numerator * t.denominator
    if isqrt(D)**2 == D:
        return F(isqrt(D), t.denominator)

    class Quad:
        def __init__(self, a, b):
            self.a, self.b = F(a), F(b)

        @staticmethod
        def parts(x):
            if isinstance(x, Quad):
                return x.a, x.b
            return x, 0

        def __add__(self, x):
            u, v = self.parts(x)
            return Quad(self.a + u, self.b + v)

        __radd__ = __add__

        def __neg__(self):
            return Quad(-self.a, -self.b)

        def __sub__(self, x):
            return self + (-x)

        def __rsub__(self, x):
            return -self + x

        def __mul__(self, x):
            u, v = self.parts(x)
            return Quad(self.a*u + D*self.b*v, self.b*u + self.a*v)

        __rmul__ = __mul__

        def __truediv__(self, x):
            u, v = self.parts(x)
            den = F(u*u - D*v*v)
            return self * Quad(u/den, -v/den)

        def __rtruediv__(self, x):
            return Quad(x, 0) / self

        def __floor__(self):
            # First round b*sqrt(D) down in units of the common denominator.
            a, b = self.a, self.b
            n = b.numerator * a.denominator
            term = isqrt(n*n*D)
            if n < 0:  # D is nonsquare, so the radical is strictly nonintegral.
                term = -term - 1
            return (a.numerator*b.denominator + term) // (a.denominator*b.denominator)

        def __ceil__(self):
            return -floor(-self)

        def __eq__(self, x):
            return (self.a, self.b) == self.parts(x)

        def __le__(self, x):
            return floor(x - self) >= 0

        def __lt__(self, x):
            return floor(self - x) < 0

        def __ge__(self, x):
            return floor(self - x) >= 0

        def __gt__(self, x):
            return floor(x - self) < 0

    return Quad(0, F(1, t.denominator))


def pick(n, limit=40):
    """Include the two extremal indices as well as interior samples."""
    if n <= limit:
        return range(n)
    return sorted({0, n - 1, n // 2, n // 5, 4 * n // 5}
                  | {T.randrange(n) for _ in range(limit)})


def times(t, v):
    return t*v[0], t*v[1]


def vertices(o, u, v):
    for i in (0, 1):
        for j in (0, 1):
            yield o[0] + i*u[0] + j*v[0], o[1] + i*u[1] + j*v[1]


def wall(nu, width, height, p, D):
    """Cover both row counts and the extremal vertices of each tile family."""
    if not height:
        return
    assert 0 < nu <= p and D*D == 1 + p*p
    m = ceil(1 / nu)
    c = 1 - p
    b = root(1 - c*c)  # sin(beta)
    a, s = 1/c, b/c
    sig = s - p
    wc = m - 1 + 6*b
    w0 = wc + 4*m*(p - nu)
    T0 = m*a + 4*b
    d = 1 / (a - b*p)
    ap = a + 10*p*p
    assert c*c + b*b == 1 and 0 < p < b < 1 and sig > 0
    assert width >= w0 > 2 and 1 <= m*nu < 1 + nu
    x0 = ceil(width - w0)
    y0 = (w0 - width + x0) / nu
    assert x0 >= 0 and 0 <= y0 < 1/nu
    assert width - x0 + nu*y0 == w0

    # For each upper-row gap l and integer shift the coordinates are
    # z+l*ap*b and l*ap*c-eta*z, where z lies in l/d + Z. Only 0<z<1
    # needs checking. For l>=2 use z<=1, for l=1 there is a single z.
    eta = p*c*d
    assert d*(c + sig*b) == 1 and d*(b - sig*c) == eta
    assert eta > 0 and ap*c >= 1 and 2*ap*c - eta >= 1
    assert 1 < 1/d < 2 and ap*c - eta*(1/d - 1) >= 1

    # w in [w0,w0+nu) subtracts a value in [0,1) from the ceiling argument.
    arg = 2/nu - T0 - 4*b - 2*s
    assert m + 1 <= T0 + 4*b + 2*s <= m + 3
    for r in {floor(arg), ceil(arg)}:
        assert 1 <= r <= m and m - 6 <= r
        H = T0 + r + 4*b
        assert 0 < 1 - s*p and (H + s*wc)/(1 - s*p) <= 4*m
        # Height and area increase with w. Test the closed interval.
        for w in (w0, w0 + nu):
            assert (H + s*w)/(1 - s*nu) <= 4*m
            area = (w*H + nu*H*H/2)/(1 - s*nu)
            loss = area - m*m - r*(m + 1)
            assert loss >= 0 and loss*loss <= 10000*m
        # Test one incoming width in each rounding case, including the tie.
        w = w0 + nu*(arg - floor(arg)) if r == floor(arg) else w0
        assert r == ceil((2 + w0 - w)/nu - T0 - 4*b - 2*s)
        assert w0 <= w - 2 + nu*(H + 2*s) < w0 + nu
        tick("wall block cases")

        def check(o, u, v, lower):
            for x, y in vertices(o, u, v):
                X, Y, Z = x - p*y, y - s*x, y - sig*x
                assert x >= 0 and X <= wc and 0 <= Y <= H
                assert 0 <= y <= 4*m and x - nu*y <= w0
                assert Z <= T0 if lower else Z >= T0
                tick("exact wall vertices")
                yield x, X, Y, Z

        # At each fixed vertex all inequalities are affine in the row index.
        # Lower rows and columns are separated in Y or in X, depending on i.
        U, V = (c, b), (-b, c)
        for i in (0, m - 1):
            for _, X, Y, _ in check((b, s*b + i*a), times(m - i, U), V, True):
                assert i*a <= Y <= (i + 1)*a and X <= wc - i*D
        for i in (0, m - 2):
            X0, Y0 = wc - i*D, (i + 1)*a
            o = ((X0 + p*Y0)/(1 - p*s), (Y0 + s*X0)/(1 - p*s))
            for _, X, Y, _ in check(o, (-1/D, p/D), times(m - i - 1, (p/D, 1/D)), True):
                assert Y >= Y0 and X0 - D <= X <= X0

        # Upper rows have 0<=j<=m-i. Their four corner indices suffice.
        for i in (0, r - 1):
            for j in (0, m - i):
                x = i + b + j*d
                for x1, _, _, Z in check((x, T0 + sig*x + i*ap), U, V, False):
                    assert x1 >= i and T0 + i*ap <= Z <= T0 + (i + 1)*ap + p
        if r >= 2:
            for i in (0, r - 2):
                o = (i, T0 + sig*(i + 1) + (i + 1)*ap + b)
                for x, _, _, Z in check(o, (1, 0), (0, r - i - 1), False):
                    assert i <= x <= i + 1 and Z >= T0 + (i + 1)*ap + b
    tick("walls")


def instance(q, k, mode):
    """Check both lengths for a single k and the specified angle budget."""
    R = q if mode == 3 else q * q
    B = q * R * R
    W = 4 * R * R
    m = W + 9
    D = 4 * R
    mu = F(4 * B, B * B - 4)
    h = B - F(4 * B, B * B + 4)
    se = F(B * B + 4, B * B - 4)
    L = k - B + h
    z = F(q + 1, q * R)
    c = (1 - z * z) / (1 + z * z)
    s = 2 * z / (1 + z * z)
    d = 1 - c
    p = s / c
    I = floor((h - 2 * D - m * p) * c)
    X0 = D + m * p
    Xi = X0 + F(I) / c
    assert I > 0 and D <= h - Xi < D + 1 / c
    assert 0 < L < k and h*se == B + mu
    assert 0 < c < 1 and c*c + s*s == 1 and 1/c == c + p*s
    for n, ell in [(k, L), (k - B, k - B)]:
        J = n - 4 - 2 * (W + 1)
        w = (ell - mu * h - J * se) / 2
        assert J > 0 and W + 1 - F(6, q) <= w <= W + 1
        H0 = m * c + s
        if q >= 64:
            assert W + 1 - F(17, q) <= H0 <= W + 1 - F(13, q)
        assert H0 < w and m * c + s + d * W > w + mu * h and W <= w
        # J_i is the integral base level of the column in slab i.
        A = (w + mu * D - H0) / d
        Bp = d * c / mu
        j0 = floor(A)
        last = floor(A + (I - 1) / Bp)
        assert 0 <= j0 <= last < W
        for i in pick(I):
            mJ = floor(A + i / Bp)
            v = X0 + i / c
            g = w + mu * (D + i / c)
            assert 0 <= g - H0 - mJ * d < d
            for t in [0, 1]:
                for offset in [0, m - mJ]:
                    x = v - mJ * p + t * c - offset * s
                    y = mJ + t * s + offset * c
                    assert (
                        0 <= x <= h
                        and 0 <= y <= w + mu * x
                        and v <= x + p * y <= v + 1 / c
                    )
                    tick("exact column vertices")
        if mode == 3:
            continue
        kappa = d * d / mu
        u = p - kappa
        assert 0 < u < p
        # Pick the phase in the interval [Xi, Xi+1), as in (10).
        goal = X0 + u + kappa * (1 - A) + (1 / c - 1)
        f = goal + ceil(Xi - goal)
        assert Xi <= f < Xi + 1
        assert Bp*(1/c - 1) == kappa
        for j in pick(last, 120):
            rj = max(0, ceil(Bp * (j + 1 - A)))
            assert rj < I
            if rj > 0:
                assert floor(A + (rj - 1) / Bp) <= j
            assert floor(A + rj / Bp) > j
            length = f - (j + 1) * u - (X0 + rj / c - j * p)
            assert length > 0
            if j >= j0:
                assert 0 <= length - floor(length) <= 1 / c - 1
            tick("exact alignment tests")
        for a, b, y in [
            (p, X0 - W * p, W),
            (u, h - f, last),
            (p, h - Xi + last * p, W - last),
        ]:
            wall(a, b, y, p, 1/c)
    tick("instances")


if __name__ == "__main__":
    # First, last and one interior k for each rounded q.
    for q in [16, 20, 23, 27, 35, 47, 64, 100, 150, 203]:
        for mode in [3, 4]:
            v = 5 if mode == 3 else 8
            for k in [(q - 1) ** v + 1, q**v, T.randrange((q - 1) ** v + 1, q**v)]:
                instance(q, k, mode)
    print(stat)
