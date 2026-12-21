"""Exact real-arithmetic rules used by the six-deletion replays.

Every query asks for a counterexample, with rational coefficients and
arbitrary real variables. Only unsat is success. There is no numerical
sampling and no appeal to a floating-point optimizer. See Replay.Box,
Replay.NineBox and Replay.Traps for the consumers of these inequalities.
"""

from z3 import Abs, And, If, Not, Or, Q, Reals, SolverFor, sat, unsat

H = Q(1, 2)
N = 512
P = Q(58, 10)
count = 0


def prove(name, domain, claim):
    global count
    if domain:
        feasible = SolverFor("QF_NRA")
        feasible.set(timeout=15_000)
        feasible.add(*domain)
        if feasible.check() != sat:
            raise ArithmeticError(f"could not exhibit a nonempty domain for {name}")
    solver = SolverFor("QF_NRA")
    solver.set(timeout=15_000)
    solver.add(*domain, Not(claim))
    result = solver.check()
    if result != unsat:
        detail = solver.reason_unknown() if str(result) == "unknown" else solver.model()
        raise ArithmeticError(f"{name}: {result} {detail}")
    count += 1


def low(x, y):
    return If(x <= y, x, y)


def high(x, y):
    return If(x <= y, y, x)


def blend(f, a, b):
    return (1 - f) * a + f * b


def inside(x, a, b):
    return And(a <= x, x <= b)


def root(t, s):
    return And(inside(t, 0, 1), s >= 1, s*s == 1 + t*t)


def subdivisions():
    a, b, t, x, l, u, m, v, w, q, f = Reals("a b t x l u m v w q f")
    # Common cut endpoints are enough, including when an integer midpoint
    # rounds asymmetrically. A cut need not bisect the parent exactly.
    prove("shared cut", [inside(x, l, u)], Or(inside(x, l, m), inside(x, m, u)))
    prove("linear order", [inside(f, 0, 1), l <= u, v <= w],
          blend(f, l, v) <= blend(f, u, w))
    prove("interior weight", [l < u, inside(x, l, u)],
          And(inside((x-l)/(u-l), 0, 1), blend((x-l)/(u-l), l, u) == x))
    prove("collapsed band", [l == u, inside(x, l, u)], x == l)
    for step, end in [(Q(1, 20), Q(1, 40)), (Q(1, 10), Q(1, 16))]:
        prove("initial moving rails", [inside(t, 0, end)], q+H*t <= q+step-H*t)
    # The quadratic order test in small.cpp (differences of rail coefficients).
    prove("quadratic order", [inside(t, 0, Q(1, N)), Or(
        And(q == 0, v*N + low(w, 0) >= 0),
        And(q > 0, q*N*N + low(v, 0)*N + low(w, 0) >= 0))], q + v*t + w*t*t >= 0)
    # At t=0 carry an infinitesimal component only to choose a path.
    # The centre (1/2,1/2) in this order means 1/2 + t/2.
    def le(p, r, z, s):
        return Or(p < z, And(p == z, r <= s))

    prove("axis splits", [le(l, a, x, q), le(x, q, u, b)],
          Or(And(le(l, a, x, q), le(x, q, m, v)), And(le(m, v, x, q), le(x, q, u, b))))
    prove("axis lower slope cut", [x >= H, q == If(x == H, H, 0), w <= H],
          le(H, w, x, q))
    prove("axis empty branch", [le(l, v, x, q), le(x, q, u, w)], le(l, v, u, w))
    prove("axis at a root", [H <= l, l < u, inside(x, l, u), q == If(x == H, H, 0)],
          And(le(l, 0, x, q), le(x, q, u, 0)))
    prove("ordinary interval at zero", [le(l, a, x, q), le(x, q, u, b)], inside(x, l, u))
    prove("same-base pruning", [t > 0, v > w], l+v*t > l+w*t)
    prove("raise lower edge", [inside(t, 0, 1), H+v*t <= x, H+w*t <= x],
          H+high(v, w)*t <= x)


def mixtures():
    x, y, f, a, b, c, d, p, q = Reals("x y f a b c d p q")
    domain = [inside(x, 0, 1), inside(y, 0, 1)]
    # Centre weights in order 00, 01, 10, 11. cut(k) omits k at BOTH tilts.
    choices = [
        (True, [(1-x)*(1-y), (1-x)*y, x*(1-y), x*y], None),
        (x+y >= 1, [0, 1-x, 1-y, x+y-1], 0),
        (x+y <= 1, [1-x-y, y, x, 0], 3),
        (x >= y, [1-x, 0, x-y, y], 1),
        (x <= y, [1-y, y-x, 0, x], 2),
    ]
    for cond, weights, omit in choices:
        w = [(1-f)*k for k in weights] + [f*k for k in weights]
        prove("eight weights", domain + [cond, inside(f, 0, 1)], And(
            sum(w) == 1, *(k >= 0 for k in w),
            sum(w[4:]) == f, sum(w[2:4]+w[6:]) == x, sum(w[1::2]) == y,
            True if omit is None else And(w[omit] == 0, w[omit+4] == 0)))
        # Every fixed-tilt cut is affine in the two centres.
        prove("affine centre", domain + [cond], sum(
            weights[i] * (p + (a if i < 2 else b) + (c if i % 2 == 0 else d))
            for i in range(4)) == p + blend(x, a, b) + blend(y, c, d))
    prove("two diagonals", domain, And(Or(x+y >= 1, x+y <= 1), Or(x <= y, y <= x)))
    # Binary form of the sum rules, iterated for the common list of terms.
    prove("mixture of signed sums", [], blend(f, a+c, b+d) == blend(f, a, b)+blend(f, c, d))
    prove("clipping before mixing", [inside(f, 0, 1), p <= a, p <= b, q <= c, q <= d],
          blend(f, p, q) <= low(blend(f, a, c), blend(f, b, d)))
    prove("outward clipping", [inside(f, 0, 1), a <= b, c <= d],
          blend(f, a, c) <= blend(f, b, d))
    prove("trapezoid commutes with mixing", [], (b-a)*(
        blend(f, x, y)+blend(f, p, q))/2 == blend(f, (b-a)*(x+p)/2, (b-a)*(y+q)/2))
    # After interpolating in tilt, each upper cut is affine in the two
    # centre coordinates. Reversed endpoints still bound a signed width.
    prove("common signed term", [a <= x, b >= y, p >= 0, c <= a-b],
          p*c <= p*high(0, x-y))
    prove("combine retained terms", [a <= x, b <= y, p >= 0, q >= 0],
          p*a + q*b <= p*x + q*y)


def curvature():
    a, b, t, A, B, S, f, h, j, u, v, w = Reals("a b t A B S f h j u v w")
    ends = [root(a, A), root(b, B), a <= b]
    prove("root Lipschitz", ends, inside(B-A, 0, b-a))
    prove("span increasing", ends, (1+a)*B <= (1+b)*A)
    prove("span limits", [root(t, S)], inside((1+t)/(2*S), H, Q(709, 1000)))
    prove("wall secant identity", [root(t, S)],
          H + t*(1+S-t)/(2*S*(1+S)) == (1+t)/(2*S))
    # Replace s(b) by its upper rounding, b by its upper rounding in
    # the subtracted term. The quotient decreases in s for b <= 1/16.
    prove("rounded slope cut", [1 <= A, A <= B, inside(a, 0, b), b <= Q(1, 16), t >= b],
          (1+B-t)/(2*B*(1+B)) <= (1+A-a)/(2*A*(1+A)))
    prove("slope cut at zero", [B >= 1, t >= 0], (1+B-t)/(2*B*(1+B)) <= H)
    # h is the interpolated root. Compute the difference of squares
    # before cancelling h+S. Both bounds are needed for area estimates.
    prove("root secant identity", [A*A == 1+a*a, B*B == 1+b*b,
          S*S == 1+blend(f, a, b)**2, h == blend(f, A, B)],
          (h-S)*(h+S) == f*(1-f)*((b-a)**2-(B-A)**2))
    prove("secant remainder", [h >= 1, S >= 1, inside(f, 0, 1), inside(j, 0, u),
          (h-S)*(h+S) == f*(1-f)*(u*u-j*j)], inside(h-S, 0, f*(1-f)*u*u/2))
    # Parametrize the half angle by r=t/(1+s). Its secant slope
    # between u and v is (1-u^2)(1-v^2)/(2(1+uv)).
    prove("half angle", [root(t, S), u*(1+S) == t],
          And(0 <= u, u < 1, t*(1-u*u) == 2*u))
    prove("half angle order", ends, a*(1+B) <= b*(1+A))
    prove("half angle slope", [a*(1-u*u) == 2*u, b*(1-v*v) == 2*v],
          (b-a)*(1-u*u)*(1-v*v) == 2*(v-u)*(1+u*v))
    prove("slope falls", [0 <= u, u <= v, v <= w, w < 1],
          (1-u*u)*(1-v*v)/(1+u*v) >= (1-v*v)*(1-w*w)/(1+v*w))
    prove("half angle concavity", [inside(f, 0, 1), h >= j,
          v-u == f*(b-a)*h, w-v == (1-f)*(b-a)*j, a <= b], v >= blend(f, u, w))


def affine_rails():
    a, b, t, A, B, S, f, d, v, z, m, w, p, q, k = Reals("a b t A B S f d v z m w p q k")
    # For each of the two signed endpoints d=h-base, v=normal velocity.
    # Negate both for the opposite endpoint. Horizontal and vertical
    # roles are exchanged by negating d and v.
    dom = [inside(f, 0, 1), t == blend(f, a, b), 0 <= a, a < b, b <= 1]
    prove("quadratic secant", [t == blend(f, a, b)],
          blend(f, A/2 - d*a + v*a*a, B/2 - d*b + v*b*b) - (S/2-d*t+v*t*t)
          == (blend(f, A, B)-S)/2 + v*f*(1-f)*(b-a)**2)
    prove("first cut debit", [inside(f, 0, 1), k >= 0, p <= f*(1-f)*k/2],
          p/2 + v*f*(1-f)*k <= high(0, v+Q(1, 4))*k/4)
    # The second cut is t*reach <= S/2 + d - v*t. No division by t
    # in this obligation, including on a zero endpoint.
    prove("second cut identity", [root(t, S), 2*w*(1+S) == t, z == H+d],
          t*(w-v) + z == S/2 + d - v*t)
    prove("positive tangent", dom + [m > 0, b <= 2*m, z >= 0],
          And(2*m >= a, 2*m >= b,
              t*blend(f, z*(2*m-a), z*(2*m-b)) <= z*m*m))
    prove("negative reciprocal", dom + [a > 0, z < 0],
          t*blend(f, z*b, z*a) <= z*a*b)
    prove("reciprocal and half angle", [t >= 0, t*p <= z, q <= w, t*(w-v)+z == S/2+d-v*t],
          t*(p+q-v) <= S/2+d-v*t)
    # Covariance of centre and root in the one-wall integrand.
    prove("marginal secant identity", [t == blend(f, a, b)],
          blend(f, (d+v*a)*A, (d+v*b)*B)-(d+v*t)*S ==
          (d+v*t)*(blend(f, A, B)-S) + f*(1-f)*v*(b-a)*(B-A))
    prove("marginal debit", [inside(f, 0, 1), inside(p, 0, f*(1-f)*k*k/2),
          inside(q, 0, k), d <= m, m >= 0],
          d*p + f*(1-f)*v*k*q <= (m+2*Abs(v))*k*k/8)
    prove("signed rounding", [1 <= A, A <= S, S <= B, p <= d],
          p*If(p < 0, B, A) <= d*S)


def quadratic_rails():
    t, s, q, v, w, y, h, z, u, x = Reals("t s q v w y h z u x")
    eps = Q(1, N)
    c = Q(249999, 10**6)
    small = [inside(t, 0, eps)]
    rail = small + [inside(v, -H, H), inside(w, -1, 1), y == q+v*t+w*t*t]
    prove("small square root", small + [root(t, s)],
          And(H+c*t*t <= s/2, s-1 <= t*eps/2))
    prove("initial wall rail", small + [root(t, s)],
          H+H*t-Q(251, 1000)*t*t <= (1+t)/(2*s))
    prove("small tangent range", rail, inside(y, q+(v+low(w, 0)*eps)*t,
                                             q+(v+high(w, 0)*eps)*t))
    prove("quadratic first cut", rail + [s/2 >= H+c*t*t],
          H+(q-h)*t+low(0, c+v+low(0, w)*eps)*eps*t <= s/2+(y-h)*t)
    prove("quadratic second cut", rail + [s/2 >= H+c*t*t, z == H+h-q, z >= 0],
          t*(N*z-v+(c-w)*t) <= s/2+h-y)
    prove("cap-only rails", rail + [q >= Q(63, 10), root(t, s)],
          y-(1+t)/(2*s) >= P-Q(1, 40))
    # Above 5.3 the band bases differ by at most a tenth.
    prove("marginal range", rail + [q >= Q(52, 10)], y-P >= -1)
    prove("small marginal", small + [y-P >= -1, 1 <= s, s-1 <= t*eps/2, x <= y],
          H+x-P-t*eps/2 <= H+(y-P)*s)
    prove("no truncation at one", rail + [q <= Q(62, 10), inside(u, -H, H), x <= y],
          H+x-P-t*eps/2+u*t <= 1)
    prove("truncated marginal", small + [inside(u, -H, H)],
          low(1, x-t/2) <= low(1, x+u*t))
    prove("zero mean", [], ((x-H*t)+(x+H*t))/2 == x)


def chord_and_area():
    t, s, h, x, y, u, v, l, r, a, b, z, d, f = Reals("t s h x y u v l r a b z d f")
    # Normalized intrinsic coordinates are (dx+t*dy,dy-t*dx)/s.
    # Signed endpoint conditions apply even to an empty interval.
    cuts = [t >= 0, inside(z, l, r), r <= s/2-t*d, t*r <= s/2+d,
            -l <= s/2+t*d, -t*l <= s/2-d]
    prove("horizontal chord", cuts, And(Abs(z+t*d) <= s/2, Abs(d-t*z) <= s/2))
    prove("vertical chord", cuts, And(Abs(-d+t*z) <= s/2, Abs(z+t*d) <= s/2))
    prove("line clipping", [inside(z, high(l, a), low(r, b))],
          And(inside(z, a, b), inside(z, l, r)))
    # Factoring a grid row does not change the sum of its true clipped
    # lengths. Telescope over each tenth or twentieth before summing rows.
    def clip(i, j):
        return high(0, low(r, j)-high(l, i))

    prove("unfactor adjacent segments", [a <= h, h <= b], clip(a, h)+clip(h, b) == clip(a, b))
    prove("drop or keep signed segment", [x <= r, l <= y],
          And(0 <= clip(a, b), low(b, x)-high(a, y) <= clip(a, b)))
    for n in (10, 20):
        prove("grid parameter", [inside(z, 0, 1)], inside((x+z)/n, x/n, (x+1)/n))
        prove("recovered density", [],
              n*clip(x/n, (x+1)/n) == high(0, low(n*r-x, 1)-high(n*l-x, 0)))
    # Each of the four cuts is affine in physical height. A signed
    # trapezoid may have a reversed section at one or both endpoints.
    prove("height interpolation", [inside(f, 0, 1), l <= a+b*x, r <= a+b*y],
          blend(f, l, r) <= a+b*blend(f, x, y))
    prove("affine width witness", [a < b, inside(h, a, b), f*(b-a) == h-a],
          And(inside(f, 0, 1), blend(f, l, r)*(b-a) == l*(b-a)+(h-a)*(r-l)))
    # For the lower horizontal edge integrate in u. For the left edge
    # integrate in -v, so the identical inequality applies.
    prove("marginal section", [s >= 1, inside(u, -H, H),
          z <= low(1, H+(y-P)*s+u*t), inside(v, H-z, H)],
          And(inside(v, -H, H), y+(v+u*t)/s >= P))
    prove("upper patch boundary", [y+h <= Q(92, 10), Abs(z-y) <= h], z <= 15-P)
    prove("clear lower edge", [y-h >= P, Abs(z-y) <= h], z >= P)
    prove("deep wall pruning", [y-h >= P-Q(1, 40), Abs(z-y) <= h], z >= P-Q(1, 40))
    prove("full tile trapezoid", [inside(z, -H, H), inside(u, -H, -H+1)],
          And(Abs(z) <= H, Abs(u) <= H, (H+H)*(1+1)/2 == 1))


def core():
    # Only the seven exceptional leaves use a joint credit. Use the
    # integer lines 7 and 8. Split the central height range at the
    # crossing x-t*(h-y)=7.5. The true clipped intervals may overlap.
    t, s, x, y, h, z, k, v, p, b, l, u, m, a, r = Reals("t s x y h z k v p b l u m a r")
    eps = Q(1, N)
    d = (1-t)/(2*s)
    dom = [root(t, s), t <= eps, inside(x, 7, 8), Abs(h-y) <= d, z == x-t*(h-y)]
    prove("central chord", dom + [Abs(k-z) <= H],
          And(Abs(k-x+t*(h-y)) <= s/2, Abs(h-y-t*(k-x)) <= s/2))
    prove("integer hit", dom, And(Or(Abs(7-z) <= H, Abs(8-z) <= H),
          If(z <= Q(15, 2), Abs(7-z) <= H, Abs(8-z) <= H)))
    prove("crossing", [t > 0, t*(k-y) == x-Q(15, 2), h >= k], x-t*(h-y) <= Q(15, 2))
    prove("opposite crossing", [t > 0, t*(k-y) == x-Q(15, 2), h <= k], x-t*(h-y) >= Q(15, 2))
    prove("constant chord centre", [t == 0], x-t*(h-y) == x)
    prove("split lengths", [l <= u], high(0, low(u, k)-l)+high(0, u-high(k, l)) == u-l)
    # Book the missing part at each end, with an upper affine bound
    # on the centre height. The first two tenths and the last suffice.
    bottom, top = y-H+Q(501, 1000)*t, t*eps/2
    prove("core debits", [root(t, s), t <= eps, y >= (1+t)/(2*s),
          y <= Q(6, 10)+H*t+t*t],
          And(inside(bottom, 0, Q(2, 10)), inside(top, 0, Q(1, 10)),
              y-d <= bottom, 1-y-d <= top))
    prove("bottom rounding", [v >= y], bottom <= v-H+Q(501, 1000)*t)
    e = Q(1, 10)
    prove("lower debit", [inside(b, 0, 2*e), inside(p, 0, m), inside(r, 0, m)],
          p*low(b, e) + r*high(0, b-e) <= m*b)
    prove("upper debit", [inside(b, 0, e), p >= 0], p*e-p*b == p*(1-b-9*e))
    for j in range(10):
        lo, hi = j*e, (j+1)*e
        missed = low(l, e) if j == 0 else high(0, l-e) if j == 1 else u if j == 9 else 0
        prove("core tenth", [inside(l, 0, 2*e), inside(u, 0, e)],
              e-missed == high(0, low(hi, 1-u)-high(lo, l)))


def symmetry():
    x, y, a, b, t, s, c, d, u, v, p, q, k = Reals("x y a b t s c d u v p q k")

    def tile(x, y, c, d):
        return And(Abs(x*c+y*d) <= H, Abs(-x*d+y*c) <= H)

    # A quarter turn sends (c,d) to (-d,c). Choose one of the four
    # powers so the first coordinate is positive and dominates.
    prove("dominant axis", [c*c+d*d == 1],
          Or(*(And(i > 0, Abs(j) <= i) for i, j in [(c, d), (-d, c), (-c, -d), (d, -c)])))
    prove("quarter turns", [], tile(x, y, c, d) == tile(x, y, -d, c))
    prove("transpose", [], tile(x, y, c, d) == tile(y, x, c, -d))
    prove("x reflection", [], tile(x, y, c, d) == tile(-x, y, c, -d))
    prove("y reflection", [], tile(x, y, c, d) == tile(x, -y, c, -d))
    prove("nonnegative slope", [c > 0, inside(d, 0, c), c*c+d*d == 1,
          t*c == d, s*c == 1], And(root(t, s), d*s == t))
    prove("rotation inverse", [c*c+d*d == 1, x == c*u-d*v, y == d*u+c*v],
          And(c*x+d*y == u, -d*x+c*y == v))
    prove("intrinsic inverse", [c*c+d*d == 1, u == c*x+d*y, v == -d*x+c*y],
          And(c*u-d*v == x, d*u+c*v == y))
    prove("scaled coordinates", [s*c == 1, s*d == t],
          And(s*(x*c+y*d) == x+t*y, s*(-x*d+y*c) == y-t*x))
    prove("positive scaling", [s >= 1], (Abs(x) <= H) == (Abs(s*x) <= s/2))
    prove("span", [root(t, s), Abs(u) <= H, Abs(v) <= H],
          And(Abs(u-t*v) <= (1+t)/2, Abs(t*u+v) <= (1+t)/2))
    # The extrema are attained by intrinsic corners (-H,H) and (-H,-H)
    # and their opposites. Thus board containment implies both lower cuts.
    prove("extrema", [root(t, s)], And((-H-t*H)/s == -(1+t)/(2*s),
          (-t*H-H)/s == -(1+t)/(2*s)))
    prove("fold to quadrant", [inside(x, H, 9-H)], inside(low(x, 9-x), H, 9*H))
    prove("wall reflection", [inside(x, 7, 8)], inside(15-x, 7, 8))
    prove("wall window", [inside(x, 7, 8), Abs(p-x) <= Q(709, 1000)],
          And(6 < p, p < 9, inside(p, P, 15-P)))
    prove("corner window", [inside(x, H, Q(68, 10)), Abs(p-x) <= Q(709, 1000)],
          p < Q(76, 10))
    prove("patch reflection", [], inside(p, P, 15-P) == inside(15-p, P, 15-P))
    # Grid reflection and normalized lengths, both along and across.
    prove("interval reflection", [inside(u, 0, 1), inside(v, u, 1)],
          And(k-(a+u) == (k-1-a)+(1-u), inside(1-v, 0, 1), (1-u)-(1-v) == v-u))
    prove("fold line and interval", [inside(u, 0, 1)],
          And(15-(a+u)/10 == (149-a+(1-u))/10, 15-b/10 == (150-b)/10))
    prove("direction rotation", [c*c+d*d == 1, x*x+y*y <= H*H],
          tile(x, y, c, d))


def selectors():
    a, b, A, B, t, s, z, p, q, f, r, x, y, u, v = Reals("a b A B t s z p q f r x y u v")
    normal = [inside(z, -1, 1), inside(t, 0, 1)]
    # Components of the two normals in the unit edge frame, scaled by s.
    # The same upper/lower corners bracket both ends of each piece.
    n = 1+z*t+Abs(z-t)
    for sign in (-1, 1):
        prove("two sector corners", normal + [sign*(z-t) >= 0], And(
            H*(1+t*z)+sign*H*(z-t) == n/2,
            -sign*H*(t-z)+H*(1+z*t) == n/2, 1+z*t >= 0))
    prove("corner projections", [s > 0, s*x == u-t*v, s*y == t*u+v],
          And(s*(x+z*y) == (1+t*z)*u+(z-t)*v, s*(y-z*x) == (t-z)*u+(1+t*z)*v))
    prove("sector seams", [], And(x+1*y == y-(-1)*x, y-1*x == -(x+(-1)*y)))
    prove("moving radius", [root(t, s), z == t], n == s*s)
    prove("moving radius floor", [root(a, A), root(t, s), a <= t], A <= s)
    between = [inside(f, 0, 1), t == blend(f, a, b)]
    # The cross-check cuts the slope interval at every positive knot.
    prove("fixed direction numerator", between + [a <= b, Or(z <= a, b <= z)],
          n == blend(f, 1+z*a+Abs(z-a), 1+z*b+Abs(z-b)))
    prove("fixed radius floor", [inside(f, 0, 1), r >= 0, s <= blend(f, A, B),
          2*r*A <= p, 2*r*B <= q], 2*r*s <= blend(f, p, q))
    prove("fixed test", [inside(x, a, b), inside(y, b-r, a+r)], Abs(x-y) <= r)
    # Moving test, after enclosing the centres in a fixed rectangle.
    prove("moving test", [inside(f, 0, 1), Abs(u-p) <= r, Abs(v-q) <= r],
          Abs(blend(f, u, v)-blend(f, p, q)) <= r)
    prove("moving projection", between, And(x+t*y == blend(f, x+a*y, x+b*y),
          y-t*x == blend(f, y-a*x, y-b*x)))
    prove("tag interpolation", [a < b, inside(t, a, b), f*(b-a) == t-a],
          And(inside(f, 0, 1), (b-a)*blend(f, p, q) == (b-t)*p+(t-a)*q))
    prove("affine tag", between, x+y*t == blend(f, x+y*a, x+y*b))
    prove("enclosure", [inside(x, a, b)], inside(z*x, low(z*a, z*b), high(z*a, z*b)))
    prove("pivot", [a <= b], And(inside(low(b, high(a, t)), a, b),
          Or(t <= a, low(b, high(a, t)) <= t), Or(t >= b, t <= low(b, high(a, t)))))
    # Translation and the two generators of the dihedral group. Flipping
    # a normal's sign also exchanges the upper and lower tile corners.
    prove("tag under reflection", [], (9-x)*p+y*q == x*(-p)+y*q+9*p)
    prove("tag under transpose", [], y*p+x*q == x*q+y*p)
    prove("opposite normal", [inside(x, a, b)], inside(-x, -b, -a))
    prove("projected bound", [Abs(p-q) <= r], inside(p, q-r, q+r))


def main():
    for group in (subdivisions, mixtures, curvature, affine_rails, quadratic_rails,
                  chord_and_area, core, symmetry, selectors):
        group()
    print(f"PASS {count} universal real-arithmetic checks for the six-deletion replays.")


if __name__ == "__main__":
    main()
