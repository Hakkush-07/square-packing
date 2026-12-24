"""Real-algebraic inputs to the two geometric lemmas in Deficiency.Steps.

All inequalities use exact coefficients. A timeout or an inconclusive
answer fails the run. No finite sampling of tilts or grid sizes.
"""

from z3 import Abs, And, If, Not, Or, Q, Reals, SolverFor, unsat


def prove(label, assumptions, conclusion):
    solver = SolverFor("QF_NRA")
    solver.set(timeout=30000)
    solver.add(*assumptions, Not(conclusion))
    result = solver.check()
    if result != unsat:
        raise ValueError((label, result, solver.reason_unknown()))
    print("Checked", label)


def projections():
    # Translate both axis minima to zero. The center is (R,R).
    # Reversing both tile axes changes no projection. Include both tilt signs.
    u, v, c, s = Reals("u v c s")
    axes = [c >= 0, s >= 0, c*c + s*s == 1]
    R, t = (c+s)/2, If(c < s, c, s)
    for sign in (1, -1):
        tilt = s if sign == 1 else -s

        def radius(x, y):
            return (Abs(c*x+tilt*y) + Abs(c*y-tilt*x))/2

        prove("diagonal minimum", axes, 2*R - radius(1, 1) == t)
        # For equal signs normalize the sum to one. The upper support
        # exceeds the projection of (1,1) after restoring positive offsets.
        prove("positive normal", axes + [u >= 0, v >= 0, u+v == 1],
              (u+v)*R + radius(u, v) >= 1)
        # For opposite signs normalize the Euclidean length to one.
        # Swapping axes gives the matching lower support.
        oblique = [u >= 0, v >= 0, c >= 0, s >= 0, u*u+v*v == 1, c*c+s*s == 1]
        h = (u-v)*R + radius(u, -v)
        prove("mixed normal", oblique, h >= u*u)
        prove("triangle", oblique, h >= u-v*t)
        # The negative lower support is the upper support for (v,-u)
        # after reflection, which exchanges the two tilt signs.
        reflected = (Abs(c*v+tilt*u) + Abs(c*u-tilt*v))/2
        prove("opposite support", [], radius(u, -v) == reflected)

    # A square strictly inside side two contains (1,1) in its interior.
    X, Y = Reals("X Y")
    inside = axes + [Abs(X) < 1-R, Abs(Y) < 1-R]
    prove("center of side two", inside, c*Abs(X) + s*Abs(Y) < Q(1, 2))

    # Both tiles meet the open corner. A same-sign normal cannot separate:
    # the earlier tile extends past (1,1), the later one meets the corner.
    # For a mixed normal (u,-v), order the tiles by increasing projection.
    a, b, A, B, t1, t2 = Reals("a b A B t1 t2")
    tiles = [z > 0 for z in (a,b,A,B)] + [z < 1 for z in (a,b,A,B)]
    x, y, hi, lo = Reals("x y hi lo")
    prove("no positive separator",
          tiles + [u >= 0, v >= 0, u+v == 1, x < 1, y < 1, hi >= 1],
          u*a + v*b + hi > u*x + v*y)
    order = tiles + [u > 0, v > 0, u*u+v*v == 1]
    separated = order + [u*a-v*b+hi <= u*A-v*B+lo]
    prove("corner order", separated + [hi >= u*u, lo <= -v*v], (A-B)-(a-b) >= 1)
    # If both meet x+y<1 then the first upper support exceeds
    # u-v while the second lower support falls short of u-v.
    prove("at most one triangle hit", separated + [hi >= u-v*t1, lo <= u*t2-v],
          Or(a+b+t1 >= 1, A+B+t2 >= 1))


def chain():
    k, d, s, c = Reals("k d s c")
    bounds = [k >= 2, d > 0, 8*d < 1, s > 0, 16*k*s == d, c > 0, c*c+s*s == 1]
    e, b = s**3, 1 - (1-d)*s/2
    prove("margin", bounds, And(e > 0, e < d, c+s < 1+2*d, b > 1-4*d))
    # The chain begins at (0,b+s), in direction (c,-s).
    # A point has intrinsic coordinates (a,v) with 0<a<1, 0<v<1.
    # The translations are i/c for 0 <= i <= k-2.
    x, y, a, v, i = Reals("x y a v i")
    tile = [a > 0, a < 1, v > 0, v < 1, i >= 0, i <= k-2,
            x == a*c+v*s, c*y == c*(b+s-a*s+v*c)+i]
    edges = [x > 0, x < c+s, y > b, c*(y-b-s)+s*x > 0,
             c*(y-b-s)+s*x < k-1, s*(y-b) > (x-c)*c]
    prove("chain supports", [k >= 2, c > 0, s > 0, c*c+s*s == 1, *tile], And(*edges))
    prove("bottom row", bounds, s*(b-1)+(1-e-c)*c > 0)
    prove("new notch", bounds, c*(b+s-1) - s/2 > 0)
    prove("shifted tile", bounds, c*(k-e-b-s) + (Q(1,2)+d)*s > k-1)
    prove("top wall", bounds, c*(k+1-e-b-s) > k-1)


if __name__ == "__main__":
    projections()
    chain()
