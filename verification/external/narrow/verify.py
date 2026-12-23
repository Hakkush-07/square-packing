"""Exact one-square inequalities for SquarePacking.Narrow.LocalBounds.

The variables c,d stand for cos(theta),sin(theta), w is W/2 and 0 <= s <= t
are the sorted absolute slopes. All square roots are positive real roots.
See the README for the correspondence between the implications and Lean.
"""
from pathlib import Path
import sys

from z3 import Abs, And, If, Or, Q, Reals

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six-deletions"))
import rules
from rules import low, prove

s, t, r, u, w, c, d, x, y, z = Reals("s t r u w c d x y z")
a, b, p, k, v = Reals("a b p k v")
ordered = [0 <= s, s <= t]
roots = [r > 0, r*r == 1+s*s, u > 0, u*u == 1+t*t]
alpha = 1-w


def support_sum(a, b, c, d):
    # Twice the orientation-dependent part of cost, homogeneous of degree 1.
    def projection(m):
        return Abs(m*c+d)+Abs(c-m*d)
    return projection(a)+projection(b)+Abs(a-b)*(Abs(c)+Abs(d))


def candidates():
    # Sort the slopes, reflect to make the smaller one positive and rotate
    # the square through a multiple of a quarter turn into the first quadrant.
    value = support_sum(a, b, c, d)
    prove("symmetries", [], And(value == support_sum(b, a, c, d),
                                value == support_sum(-a, -b, c, -d),
                                value == support_sum(a, b, -d, c)))
    prove("quarter turns", [], Or(And(c >= 0, d >= 0), And(-d >= 0, c >= 0),
                                   And(-c >= 0, -d >= 0), And(d >= 0, -c >= 0)))

    # Use the rational parametrization of the entire quadrant, including
    # its endpoints. D clears the denominators in the three support terms.
    D = 1+p*p
    prove("orientation parameter", [c >= 0, d >= 0, c*c+d*d == 1, p*(1+c) == d],
          And(p >= 0, p <= 1, D*c == 1-p*p, D*d == 2*p))
    prove("homogeneity", [x > 0], support_sum(a, b, x*c, x*d) == x*value)
    domain = ordered+[0 <= p, p <= 1]
    aligned = 2*D*(1+s+t)
    same = support_sum(s, t, 1-p*p, 2*p)
    opposite = support_sum(s, -t, 1-p*p, 2*p)
    prove("nonnegative numerators", domain, And(D > 0, opposite >= 0))
    prove("same signs", domain, same >= 2*D*(1+t-s))
    prove("endTile, any width and signs", [c*c+d*d == 1],
          support_sum(0, a, c, d)/2-w*Abs(a) >= 1+alpha*Abs(a))
    # The opposite-sign cost is at least the smaller of the aligned cost
    # and K(s,t). Clear positive radicals by squaring the second comparison.
    prove("opposite signs st <= 1", domain+[s*t <= 1],
          Or(opposite >= aligned,
             opposite**2*(1+s*s) >= (2*D*(1+s*s+s+t))**2))
    prove("opposite signs st >= 1", domain+[s*t >= 1],
          Or(opposite >= aligned,
             opposite**2*(1+t*t) >= (2*D*(1+t)*(s+t))**2))
    prove("small product cost", ordered+roots,
          (1+s*s+s+t)/r-w*(s+t) == r+(1/r-w)*(s+t))
    prove("large product cost", ordered+roots,
          (1+t)*(s+t)/u-w*(s+t) == ((1+t)/u-w)*(s+t))


def fold(t):
    return If(t <= 1, t, 1/t)


def variation():
    # R(X) = min(1,F(X+1/X)), R(0) = 1. F increases, and span decreases.
    prove("positive fold", [t > 0], And(fold(t) == low(t, 1/t), fold(t) > 0))
    prove("fold is 1-Lipschitz", ordered, And(0 <= fold(s), fold(s) <= 1,
          fold(s) <= s, Abs(fold(s)-fold(t)) <= t-s))
    prove("aligned and same-sign cases", ordered+[w <= 1, x <= 1, 0 <= y, y <= t-s],
          And(1+t-s-w*(t-s) >= x+alpha*y, 1+s+t-w*(s+t) >= x+alpha*y))
    prove("span order", [0 < x, x <= y, y <= 1], And(x+1/x >= y+1/y, y+1/y >= 2))
    prove("root order", [x >= y, y >= 2, r > 0, u > 0, r*r == x*x+2*x,
                          u*u == y*y+2*y], r-u >= x-y)
    prove("F order", [x >= y, w <= 1, r-u >= x-y], r-w*x >= u-w*y)
    prove("R decreases, including zero", [x >= y], And(1 >= low(1, x), low(1, x) >= low(1, y)))
    prove("radical at a reciprocal pair", [t > 0, u > 0, u*u == 1+t*t],
          And((1+t)*u/t > 0, ((1+t)*u/t)**2 == (t+1/t)**2+2*(t+1/t),
              fold(t)+1/fold(t) == t+1/t))

    # For st >= 1, K = F(t+1/t) + ((1+t)/u-w)*(s-1/t).
    large = ordered+roots+[s*t >= 1]
    prove("large product fold", large, And(t >= 1, fold(t) == 1/t, fold(s) >= 1/t,
                                          s-1/t >= Abs(fold(s)-fold(t)), 1+t > u))
    prove("large product identity", large,
          ((1+t)/u-w)*(s+t) == (1+t)*u/t-w*(t+1/t)+((1+t)/u-w)*(s-1/t))
    prove("positive excess", [v >= alpha, w <= 1, x >= y, y >= 0, a >= b],
          a+v*x >= b+alpha*y)

    # For st <= 1, v = f(t), reduce Q(s) = K(s,t) + alpha*s to s=0,v.
    prove("small product fold", ordered+[s*t <= 1],
          And(fold(s) == s, s <= fold(t), fold(t)*t <= 1, fold(t) <= t))
    prove("Q at zero", [v <= t, w <= 1, x <= 1], 1+alpha*t >= x+alpha*v)
    prove("Q secant identity", [r > 0, r*r == 1+s*s],
          r+(1/r-w)*(s+t)+alpha*s == 1+alpha*t+s*(2*alpha-s/(1+r)*((s+t)/r-1)))
    # Q(s) < Q(0) forces both factors of the product in the secant to
    # be positive. They increase weakly until v because vt <= 1.
    band = [0 <= s, s <= v, t >= 0, v*t <= 1, r > 0, r*r == 1+s*s,
            u > 0, u*u == 1+v*v]
    prove("first factor", band, And(s/(1+r) >= 0, s/(1+r) <= v/(1+u)))
    prove("second factor", band, (s+t)/r <= (v+t)/u)
    prove("Q minimum at an endpoint", [0 <= s, s <= v, 0 <= a, a <= b, c <= d, w <= 1,
          s*(2*alpha-a*c) < 0], And(c > 0, v*(2*alpha-b*d) <= s*(2*alpha-a*c)))
    # At v=1/t we recover F. At v=t compare 2t with t+1/t.
    prove("reciprocal endpoint", [t >= 1, r > 0, r*r == 1+1/(t*t), u > 0, u*u == 1+t*t],
          r+(1/r-w)*(1/t+t) == (1+t)*u/t-w*(t+1/t))
    prove("equal endpoint", [0 < t, t <= 1, u > 0, u*u == 1+t*t],
          And(u >= 1, 2*t <= t+1/t, u+(1/u-w)*(t+1/t) == (1+t)*u/t-w*(t+1/t)))
    prove("equal endpoint comparison", [u >= 1, 0 <= a, a <= b],
          u+c*a >= low(1, u+c*b))
    prove("finish variation", [s <= v, k+alpha*s >= x+alpha*v, y <= x],
          k >= y+alpha*Abs(s-v))


def odd():
    root2 = [z > 0, z*z == 2]
    prove("F at two", root2, And(2*z > 0, (2*z)**2 == 8, 2*z-2*w == 2*z-w*2))
    prove("R(X) >= m", root2+[2*w >= 2*z-1, x >= 2*z-2*w], low(1, x) >= 2*z-2*w)
    prove("straddle", [0 <= s, s <= 1, t >= 1],
          Abs((s-1)+(1-1/t)) == Abs(fold(s)-fold(t)))
    prove("both large", [1 <= s, s <= t], s-1/t >= Abs((1-1/s)+(1-1/t)))

    # The only remaining case is 0 <= s <= t <= 1. Multiply K by r.
    small = ordered+[t <= 1, r > 0, r*r == 1+s*s]
    prove("first alternative", small+[2*s <= 1, 24*w <= 23],
          r*r+(1-w*r)*(s+t) >= r*(1+alpha*(t-s)))

    def excess(t, w):
        return r*r+(1-w*r)*(s+t)-r*(2*z-2*w+(1-w)*(2-s-t))

    base = z-Q(1, 2)
    prove("worst width", small+[2*s >= 1, w >= base], excess(t, w) >= excess(t, base))
    for end in (s, 1):
        prove(f"second alternative t={end}", root2+small+[2*s >= 1], excess(end, base) >= 0)
    prove("affine in t", [], excess(t, w) == excess(0, w)+t*(excess(1, w)-excess(0, w)))
    prove("endpoint interpolation", [s <= t, t <= 1, a+b*s >= 0, a+b >= 0], a+b*t >= 0)


if __name__ == "__main__":
    candidates()
    variation()
    odd()
    print(f"PASS narrow rectangle tile bounds, {rules.count} exact real implications")
