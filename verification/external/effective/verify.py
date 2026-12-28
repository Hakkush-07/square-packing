"""Exact scalar checks for Two angle thresholds for square deficiency.

Python 3.10+, standard library only. The inputs to the rate and triangle
tests are also specified in Deficiency/Effective/{Levels,Tail}.lean.
See README.md for the analytic assumptions and rounding conventions.
"""
from fractions import Fraction as F
from math import isqrt


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


half = F(1, 2)
S = 10**9
rows = [tuple(map(F, line.split())) for line in """
.047 .452 .01875 .0443 .8853 4.97
.030 .470 .0117 .0277 .874 4.67
.017 .480 .0075 .0175 .867 4.375
.012 .486 .00548 .01295 .869 4.251
""".strip().splitlines()]


def setrow(i):
    global u, T, D, H, R, K, m, A, rho
    u, T, D, H, R, K = rows[i]
    m, A, rho = half - T, half + H + sqrt_up(half), D / u


def down(x, scale=S):
    return F((x * scale) // 1, scale)


def sqrt_down(x):
    return F(isqrt((x * S * S) // 1), S)


def sqrt_up(x):
    return sqrt_down(x) + F(1, S)


def f(x):
    return x * x - max(0, x - rho)**2


def lower(t):
    v = H / (m + t)
    return min(1, down(half + H + (1 - v) / (2 * sqrt_up(1 + v * v))))


def width(a):
    return sqrt_up(half - (a - half - H)**2)


def out(t, top):
    # Horizontal separation from a middle center in [1,top].
    a = lower(min(t, T - H))
    return T + width(a) - sqrt_down(1 - max(A - 1, top - a)**2)


def contacts():
    """Sections 2–3a. Separation, and up to three white contacts."""
    M = m / D
    j = D * (m * m + D * D) / (m * m - D * D)
    check(j < m and M > F('2.54') and D + j < H and H / m <= 1 and H <= F('.05'))
    check((M**4 - 6 * M**2 + 1) * (M * M + 1) > (M * M - 1)**2, 'angle')
    check(2 * m + D + j < half)
    g = lower(0)
    W = width(g)
    B = T + W
    sigma = sqrt_down(1 - (A - g)**2)
    s1 = sqrt_down(1 - (A - 1)**2)
    check(g > half + H and B - sigma < half and 2 * (B - sigma) < s1 and 2 * sigma > B)
    check(sigma + s1 - B - width(1) > -H and T + H < half, 'outer hit')
    check(out(T - F('.25'), A) < T - F('.25'), 'outer order')
    check(K * f(T) >= 1, 'two')
    L = F('.28')
    top = half + H + sqrt_up(1 + 2 * H / L) / 2
    n = 3000
    for long in [False, True]:
        cap = [out(F(i, n), top if long else A) for i in range(n // 2 + 1)]
        best = F(10)
        for i in range(n // 2):
            # x >= y. For x in [i/n,(i+1)/n], find an upper bound on y.
            l, r = 0, i + 1
            if F(i, n) > cap[i] + cap[0]:
                continue
            while r - l > 1:
                j = (l + r) // 2
                if F(i + j, n) > cap[i] + cap[j]:
                    r = j
                else: l = j
            z = 2 * T - F(i + 1, n)
            y = min(z / 2, F(r, n))
            rest = z - y
            mid = f(rest) if long or rest <= L else f(L) + 2 * rho * (rest - L)
            best = min(best, f(F(i, n)) + f(y) + mid)
        print('three', long, down(2 / best, 100000))
        check(K * best >= 2, 'outer', 2 / best)


def zcap(l, branch):
    if branch == 2:
        return min(F('1.85'), 2 * K * f(l / 2))
    return min(F('1.04'), K * f(l - (F('.06') if branch == 1 else 0)))


def arcs():
    """Section 4. Exposed arcs and the two signs of a black neighbor."""
    r2 = sqrt_down(F(2))
    best = F(1)
    g = lower(0)
    W = width(g)
    B = T + W
    sigma = sqrt_down(1 - (A - g)**2)
    b0, b1 = F('-.08'), F('.12')
    def branch(r): return 0 if r <= b0 else (1 if r <= b1 else 2)
    check(b1 + width(lower(T - b1)) < sigma and width(1) < sigma, 'upper')
    for i in range(-int(T * 1000), int(T * 1000)):
        lo, hi = F(i, 1000), F(i + 1, 1000)
        a0 = F(1) if hi <= -H else lower(T - max(abs(lo), abs(hi)))
        w = width(a0)
        if hi <= b1:
            cap = out(0 if hi <= b0 else F('.06'), A)
            check(hi + w < sqrt_down(1 - (A - a0)**2) - cap, 'one', i)
        z = zcap(T + lo, branch(hi))
        sine = (z - z**3 / 12 + z**5 / 480 - z**7 / 40320) / sqrt_up(F(2))
        cosine = 1 - z * z / 4 + z**4 / 96 - z**6 / 5760
        a1 = half + H + sqrt_up(half - min(0, hi)**2)
        for a in (a0, a1):
            top = hi + w - (a0 - half - H) * (a - a0) / w
            for b in (0, max(0, top)):
                rhs = (a * a + b * b) / (R * r2)
                val = (a - b) * cosine + min(0, a - b) * z**8 / 645120 + (a + b) * sine
                best = min(best, val - rhs, a + b - rhs)
                check(val > rhs and a + b > rhs, 'arc', i, a, b, val - rhs, a + b - rhs)
    print('arc slack', down(best, 100000))
    n = 200
    cells = [(F(i, n), zcap(T + F(i + 1, n), branch(F(i + 1, n))))
             for i in range(int(-T * n) - 1, int(T * n) + 1)]
    for lo, z in cells:
        for x, zx in cells:
            if x > lo:
                break
            check(z + zx - F('2.22') <= K * f(max(0, lo + x)), 'opposite', lo, x)

# All fixed point numbers have denominator 10**12 unless otherwise mentioned.
SCALE = 10**12


def up(x):
    return -((-x * SCALE) // 1)


def low(x):
    return (x * SCALE) // 1


def ceildiv(x, y):
    return -(-x // y)


def cosine_data(u):
    s = sqrt_up((1 - sqrt_down(1 - 4 * u * u)) / 2)
    return s, sqrt_down(1 - s * s)
choices = """
20 16 50
30 18 55
42 23 59
52 28 65
46 24 70
50 26 76
48 25 82
52 26 87
53 28 93
56 30 100
58 33 84
60 36 92
62 40 100
68 43 100
70 50 100
68 50 90
73 55 100
73 60 100
73 70 100
75 85 100
78 80 95
72 60 90
65 50 80
"""


def two_levels(d, k, r, nd, idx):
    """Sections 8–9a. Return the number of terminal parameter cells."""
    u, T, D, H, R, K = rows[idx]
    r = F(r)
    check(0 < r < u and nd > 0)
    S = SCALE
    B = K * R * d / 2
    sr, cr = cosine_data(r)
    _, cu = cosine_data(u)
    check(0 < cr <= 1 and 0 < cu <= 1)
    fac = up((F(1, 2) + (r + u) / (2 * cu**2)) / (u - r))
    cap = up((u - r) / r)
    cap2 = up((u / r)**2 - 1)
    tests = []
    for line in choices.strip().splitlines():
        h, p, beta = map(int, line.split())
        h, p, beta = F(h, 100), F(p, 10), F(beta, 100)
        check(1 <= p and 0 < h <= p / (1 + p) and F(1, 2) <= beta <= 1)
        mu = h * (1 - h * (1 + 1 / p) / 2)
        w = mu * (1 + (beta + sr) / R) + mu**2 * (1 + 1 / p) / (4 * R)
        ell = min(h, mu / cr)
        e = (ell + sr * (h + p / 2)) / (cr**2 * (1 + cr)) + F(2, 3) * (1 - beta)**3 * p / (beta * cr**2)
        Y = mu * k - h * d - 3
        check(Y > 0)
        # Normalize the left side, end cost and energy by h.
        tests.append((low(Y / h), up(w / (r * h)), up(p * d / (2 * h)), up(e / h),
                      up(1 / (4 * cu**3 * (1 + cu) * h))))

    def attempt(a, z0, z, g, budget, q0, q1):
        # Section 9a. Every quantity except q0,q1 and loop indices is
        # scaled by S. Intermediate products are unbounded integers.
        # Here a,z,g are upper bounds for A, Z, G. The range for |delta|/Z
        # is [q0/100,q1/100]. The spare budget has upper bound 'budget'.
        qbase = ceildiv(40000 * (a * a + a * z) + q1 * q1 * z * z - max(0, 3 * q0 * z0 - 200 * g)**2, 40000 * S)
        check(qbase >= 0 and g > 0 and budget > 0)
        floorP = []
        for Y, W, P, E, U in tests:
            l = ceildiv(W * z, S)
            # Decrease Y/h and increase w Z/(rh) before minimizing
            # over the entire [0,q1/100] interval of imbalances.
            if (100 + q1) * l <= 100 * Y:
                t = 100 * (Y - l)
                lhs = (t + isqrt(t * t - (q1 * l)**2)) // 200
            else:
                lhs = max(0, Y - l) // 2
            base = lhs * S // g - P - ceildiv(E * a, S) - ceildiv(U * qbase, S)
            if base > 0:
                floorP.append((base, U))
        if not floorP:
            return False
        # Two simultaneous bounds for the layer integral.
        upper = ceildiv(cap2 * (10000 - q0 * q0) * z * z, 10000 * S * S)
        suminv = 0
        for j in range(1, nd + 1):
            v = min(ceildiv(j * budget, nd), ceildiv(cap * z, S))
            inc = 2 * min(ceildiv(v * (v + 2 * z), S), upper)
            # Leave one fixed-point unit of strict slack for Rates in Lean.
            denom = max(base - ceildiv(U * inc, S) for base, U in floorP) - 1
            if denom <= 0:
                return False
            suminv += ceildiv(S * S, denom)
            if suminv * budget * fac >= nd * S**3:
                return False
        return True

    # Only d = 9 imports the integral cap from row 2. The trial
    # costs and all the other quantities still come from row 0.
    parts = [0, 60, 80, 92, 100]
    if d == 9:
        parts = [0, 25, 50, 60, 70, 80, 86, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100]
        check(idx == 0 and 0 < r <= rows[2][0] and 0 < rows[2][4] <= R)
        check(rows[2][-1] == F('4.375') and K == F('4.97'))

    def visit(i, j, n):
        # Coordinates A/B, Z/A. Include all lower-dimensional cases.
        if d == 9 and K * i > rows[2][-1] * n:
            return 1
        a0 = low(B * i / n)
        a = up(B * (i + 1) / n)
        z0 = a0 * j // n
        z = ceildiv(a * (j + 1), n)
        g = ceildiv(a * (n - j), n)
        budget = up(B * (n - i) / n)
        args = a, z0, z, g, budget
        if attempt(*args, 0, 100) or all(attempt(*args, l, h) for l, h in zip(parts, parts[1:])):
            return 1
        check(n < 2**14, 'two level', d, k, r, i, j, n)
        return sum(visit(ii, jj, 2 * n) for ii in (2 * i, 2 * i + 1) for jj in (2 * j, 2 * j + 1))

    return visit(0, 0, 1)


def fourier(row, N, C, eps, c, b, l, m, h, p, target):
    """A monotone function on a simplex, via interval upper bounds."""
    setrow(row)
    N, C, eps, c, b, l, m, h, p, target = map(F, (N, C, eps, c, b, l, m, h, p, target))
    tau = b / N
    eta = c / N**2
    L = l * N
    check(R * K <= C and 0 < eps < c < b * N and tau <= u <= F('.02') and R >= F('.85'))
    check(p >= 1 and 0 < h <= p / (p + 1) and m > 0 and L > 0)
    mu = h * (1 - h * (1 + 1 / p) / 2)
    w0 = mu * (1 + F('1.025') / F('.82')) + mu**2 * (1 + 1 / p) / (4 * F('.85'))
    e0 = F('.502') * (F('1.021') * h + F('.0105') * p)
    c1 = (F('.25') * (1 / m + 2 / L) + F('.18') * tau * (2 + 2 * m / L)
        + F('.31') * tau * (2 / m + 4 / L + 2 * m / L**2) + F('1.04') * m * (tau**2 + eta**2))
    c2 = F('.55') + F('1.2') / m + F('1.2') / L
    base = (1 / N**2 + F('.25') * C**2 * ((F('1.65') + F('6.5') * tau) / l + 14 * b * b / N)
          + F('5.3') * C * C * c * c / N**3)
    gain = F('.18') + F('.31') / L + F('1.35') * c * l / N
    def bound(a, y, v):
        W = (F('1.6') + F('6.5') * tau) * C**2 * c / N + F('6.4') * (a + y) * (eps * a + c * (y + v)) / N
        D = eps * a + c * c * y / (2 * (c - eps))
        X = F('6.4') * (a + y) * gain * b
        Z = (c2 / N + F('2.04') * D) / (b - c / N)
        trade = v * sqrt_up(Z**2 + F('.64') * X * Z)
        E = (base + c1 * y / (c - eps) + gain * W + F('1.02') * (30 + 950 * tau) * D / N + trade) / F('.995')
        cost = e0 * a / (2 * N * N) + p / (2 * N**2) + F('.262') * h * y / (c - eps) + F('.251') * E
        return (h / N**5 + 3 / N**8 + a / 2 * max(3 * w0 / (2 * eps * N**3), cost)) / mu
    # The bound is increasing in each coordinate. Use upper corners
    # (i+1,j+1,n-i-j) in mesh units for the variables a,y,v.

    def visit(i, j, n):
        val = bound(C * (i + 1) / n, C * (j + 1) / n, C * (n - i - j) / n)
        if val < target:
            return 1
        check(n < 2**16, 'Fourier', N, i, j, n, down(val, 1000))
        return sum(visit(x, y, n * 2) for x in (2 * i, 2 * i + 1) for y in (2 * j, 2 * j + 1) if x + y < 2 * n)
    return visit(0, 0, 1)


def icbrt(x):
    a, b = 0, x + 1
    while b > a + 1:
        m = (a + b) // 2
        if m**3 <= x:
            a = m
        else:
            b = m
    return a


def auxiliary():
    """Rational bounds used in the geometric and analytic reductions."""
    lo, hi = F('3.14159'), F(22, 7)
    check(lo / sqrt_up(F(2)) > F('2.22'))
    check(F('.958') > sqrt_up(half) + F('.25'))
    check(F('.928') > sqrt_up(half) + F('.22'))
    check(F('.661')**2 < 1 - F('.75')**2)
    check(F('.261') > sqrt_up(half) - sqrt_down(F('.25') - F('.22')**2))
    for i in range(len(rows)):
        setrow(i)
        check(T * 1000 == int(T * 1000) and T > F('.32'))
        check(R > sqrt_up(half) and R < 1 and D < F('.25') and rho > 0)
        check(u <= F('.047') and 3 * F(1, 4) + 2 * (1 + F('.048')) < 3)
        check(sqrt_up((1 - sqrt_down(1 - 4 * u * u)) / 2) < F('.048'))
    # Narrow strip, wide strip and influence of nearby centers.
    check(1 - F('.928')**2 > F('.372')**2 and 1 - F('.834')**2 > F('.551')**2)
    check(F('.924')**2 + F('.377')**2 < 1)
    check((F('1.668') - sqrt_down(F('.25') - F('.22')**2))**2 + F('.22')**2 < F('1.24')**2)
    for a in (half, F('1.24')):
        for b in (half, F('1.24')):
            check(a * a + b * b - sqrt_down(F(2)) * a * b < 1)
    check(7 * F('2.05') * 4 / F('.44')**2 < 300)
    check(1 - F('.958')**2 > F('.286')**2)
    check(sqrt_up(half) - sqrt_down(F('.1875')) < F('.286'))
    check(F('.928')**2 + F('.297')**2 < 1)
    check((F('1.50') - sqrt_down(F('.1875')))**2 + F('.25')**2 < F('1.10')**2)
    # The cosine law needs a LOWER bound. Use 2*pi/7 < 44/49
    # and a sixth-degree Taylor lower bound at this larger angle.
    x = 2 * hi / 7
    check(0 < x < 1 and 1 - x * x / 2 + x**4 / 24 - x**6 / 720 > F('.62'))
    for a in (half, F('1.1')):
        for b in (half, F('1.1')):
            check(a * a + b * b - 2 * F('.62') * a * b < 1)
    check(F('.84') + F('1.002') * F('2.05') * 6 / half < 26)
    check(26 + hi * (1 + F('.501') * F('.02')**2) < 30 and hi * F('1.002') * 300 < 950)
    check(2 / lo < F('.64'))
    check(F('1.003') * 4 / 3 < F('1.35') and F('1.003') * 21 / 4 < F('5.3'))
    check(F('1.021')**2 + F('1.071')**2 < F('1.50')**2)
    check(F('.041') / (2 - F('.041')) < F('.025'))
    # All Fourier rows use tau <= .02.
    t = F('.02')
    s = sqrt_up((1 - sqrt_down(1 - 4 * t * t)) / 2)
    c = sqrt_down(1 - s * s)
    check(s < F('.0201') and c > F('.99979'))
    check(1 / (c**3 * (1 + c)) < F('.501') and 1 / (c**3 * (1 - 2 * s * s)) < F('1.002'))
    check(2 * s / c < F('.041') and 1 / c**2 < F('1.002') and (half + s / c) / 2 < F('.262'))
    check(F('1.002') * F('2.01') / 2 < F('1.01') and hi * F('2.01') < F('6.4'))
    check(2 * hi * F('.251') < F('1.6') and 2 * hi * F('1.01') < F('6.5'))
    z = (F('1.002') * t)**2
    check(4 * hi**2 * (F('.501') * (F('.501') / 4 + F('1.01') * t)
                       + (1 + z) * F('2.01')**2 / (16 * (1 - z))) < 14)
    check((2 * hi)**2 * 2 / (c * c * (1 + c)) < F('6.4')**2 < 42)
    v = c - s
    check((1 + s / (1 + c)) / (c * v) < F('1.033'))
    check(v > F('.979') and 1 / (lo * v) + F('1.033') * t < F('.347'))
    check((1 - hi**2 * (1 - v)**2 / 6)**2 > F('.995'))
    check(2 / (c * (1 + c) * (1 - 2 * s * s)) < F('1.003'))
    check(F('.347') * F('1.033') * F('1.021') < F('.37') and F('.347')**2 < F('.121'))
    check(F('.347') * (1 + F('1.033') * t) * F('1.021') / 2 < F('.182'))
    check(2 * (F('.182') + F('1.003') * t * t * F('.511')) + 1 / (2 * lo) < F('.55'))
    check(2 * F('.511') * F('1.021') + 1 / (4 * lo**2) < F('1.2'))
    pb = (1 + F('1.033') * t) / (2 * lo * v)
    check(pb * F('1.033') * F('1.021') < F('.18'))
    check(F('.347') * F('1.033') / 2 < F('.18'))
    check(F('.121') + F('.18') < F('.31'))
    check(F('.121') + F('.72') * t * t + 5 / (4 * lo**2) < F('.25'))
    check(F('.167') > (1 + F('1.033') * F('.02')) / (2 * F('3.14159') * F('.979')))
    check(F('.167') * F('1.033') * F('1.021') < F('.18'))


# (first d, last d, grid if a singleton or multiplier otherwise,
#  row number, discard level, integral subdivisions, terminal cells)
BANDS = [
    (9, 9, 4030, 0, ".016", 40, 5710),
    (10, 10, 5300, 0, ".016", 32, 1933),
    (11, 11, 6800, 0, ".016", 20, 961),
    (12, 12, 8400, 0, ".016", 20, 991),
    (13, 13, 10500, 0, ".016", 20, 487),
    (14, 15, "11.5", 0, ".016", 16, 473),
    (16, 17, "10", 1, ".010", 16, 1679),
    (18, 26, "9.5", 1, ".010", 16, 14136),
    (27, 33, "9.5", 2, ".006", 16, 3850),
    (34, 70, "9.5", 2, ".007", 16, 7969),
    (71, 100, "9.5", 3, ".005", 16, 6414),
]


def finite_cutoffs():
    """Inclusive starting sides tested below, also used by the side calculator."""
    return {d: cutoff if start == end else icbrt(int(F(cutoff)**3 * d**8))
            for start, end, cutoff, *_ in BANDS
            for d in range(start, end+1)}


def verify():
    auxiliary()
    for i in range(len(rows)):
        setrow(i)
        print("Geometry row", i)
        contacts()
        arcs()

    for d, k in ((1, 12), (2, 74), (7, 2063), (8, 2944), (9, 4031), (10, 5338)):
        check((2 * (k - 1)) ** 3 < 23**3 * d**8 <= (2 * k) ** 3)
    check(F(23, 2) ** 3 < F(5, 2) ** 8)
    cutoffs = finite_cutoffs()
    seen = []
    for start, end, cutoff, row, level, steps, expected in BANDS:
        leaves = 0
        for d in range(start, end + 1):
            seen.append(d)
            k = cutoffs[d]
            if start == end:
                check(k == cutoff)
            else:
                cube = F(cutoff) ** 3 * d**8
                check(k**3 <= cube < (k + 1) ** 3)
            check((2 * k) ** 3 <= 23**3 * d**8)
            if d >= 18:
                check((2 * k) ** 3 <= 19**3 * d**8)
            leaves += two_levels(d, k, level, steps, row)
        check(leaves == expected, start, end, leaves)
        print(f"Two levels, d in [{start}, {end}]: {leaves} terminal cells")
    check(seen == list(range(9, 101)))

    # First Fourier row suffices for the entire remaining range.
    check(F("4.65") ** 3 < 101)
    cells = fourier(2, "4.65", "3.794", ".012", ".143", ".079", "9.5", 33, ".65", 9, "9.5")
    check(cells == 2019, cells)
    print(f"Fourier, d >= 101: {cells} terminal cells")


if __name__ == "__main__":
    verify()
