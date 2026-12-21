"""Universal real inequalities for the eight line and selector replays.

Use the common centre, subdivision, curvature, clipping and symmetry rules
from the tenth-grid proof. All coordinates below are in physical units.
"""
from pathlib import Path
import sys

from z3 import Abs, And, If, Or, Q, Reals

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six-deletions"))
import rules
from rules import H, blend, high, inside, low, prove, root


def rays():
    a, b, u, v, x, y, s, t, g, q, f, k = Reals("a b u v x y s t g q f k")
    # Restrict a homogeneous inequality to each of the four faces with
    # max(|a|,|b|)=1, then to the intervals cut out by the axes, shifts
    # and the two normals. Opposite directions give the same inequality.
    prove("direction chart", [Or(a != 0, b != 0), k == high(Abs(a), Abs(b))],
          And(k > 0, Or(Abs(a) == k, Abs(b) == k), Abs(a) <= k, Abs(b) <= k))
    prove("homogeneity", [k > 0], (Abs(k*a) <= Abs(k*b)+Abs(k*x)) ==
          (Abs(a) <= Abs(b)+Abs(x)))
    for m,n in ((1,2),(2,8)):
        # The stored intercept and slope pass through both chart knots.
        intercept, slope = (x-y)/(n-m), (n*y-m*x)/(n-m)
        prove("two chart knots", [], And(
              m*intercept+slope == y,n*intercept+slope == x))
    prove("outward affine shift", [t >= 0,a <= x,b <= y], a+b*t <= x+y*t)
    prove("axis fallback", [root(t,s),Abs(v)*(2+t*t) <= 1+t],
          Abs(v) <= (1+t)/(2*s))
    prove("fixed support signs", [x*y >= 0, inside(f, 0, 1)],
          Abs(blend(f, x, y)) == blend(f, Abs(x), Abs(y)))
    prove("cone interpolation", [Abs(a) <= x, Abs(b) <= y, inside(f, 0, 1)],
          Abs(blend(f, a, b)) <= blend(f, x, y))
    # The two possible sign changes on the unit charts are t and -t.
    prove("chart signs", [inside(t, 0, 1), inside(x, -1, 1), inside(y, x, 1),
          Or(y <= t, x >= t), Or(y <= -t, x >= -t)],
          And(1+t*x >= 0, 1-t*x >= 0, (x-t)*(y-t) >= 0, (x+t)*(y+t) >= 0))
    # Reflect the local x coordinate to undo the sign of the tilt after
    # transposition. f is even in the first and odd in the second slot.
    prove("left reach", [], Abs(a*u-b*v+g) == Abs(a*(-u)-b*(-v)-g))
    prove("vertical row", [], And(
          Abs(a*u-b*v+g) == Abs((-a)*(-u)-b*v+g),
          Abs(a+b*t)+Abs(b-a*t) == Abs(b-t*a)+Abs(-a-t*b)))
    for m in (1, 2, 8):
        # The value on the unit chart at 1/m is A_m/m or B_m/m.
        prove("knot scaling", [], m*(a*u-v+g/m) == m*a*u-m*v+g)
        dom = [root(t, s)]
        P = (m+t+Abs(1-m*t))/(2*s)
        N = (m+1+(m-1)*t)/(2*s)
        def upper(a, b, shift):
            return a*u-b*v+shift <= (Abs(a+b*t)+Abs(b-a*t))/(2*s)
        prove("fixed rays", dom, And(
            upper(m, 1, g) == (m*u <= P+v-g),
            upper(m, -1, -g) == (m*u <= N-v+g),
            upper(1, m, q) == (u <= N+m*v-q),
            upper(1, -m, -q) == (u <= P-m*v+q)))
    prove("diagonal and axes", [root(t, s)], And(
          And(upper(1, 1, g), upper(1, -1, -g)) == (u <= 1/s-Abs(v-g)),
          upper(1, 0, 0) == (u <= (1+t)/(2*s)),
          (Abs(-v) <= (Abs(t)+1)/(2*s)) == (Abs(v) <= (1+t)/(2*s))))
    prove("edge normals", [root(t, s), t > 0], And(
          upper(1, t, g) == (u <= s/2 + t*v-g),
          upper(t, -1, -q) == (t*u <= s/2-v+q)))
    prove("ordinary membership", [root(t, s)], And(
          Abs(u-t*v) <= s/2, Abs(t*u+v) <= s/2) ==
          And(Abs((u-t*v)/s) <= H, Abs((t*u+v)/s) <= H))
    # q = q0 + t*q1. This reduces exactly to affine_rails' signed
    # reciprocal term, including the one-sided endpoint at t=0.
    prove("shifted second cut", [root(t, s), t > 0],
          (s/2-(v+t*b)+q+t*g)/t == (H-v+q)/t + g-b+t/(2*(1+s)))
    prove("fixed diagonal concavity", [inside(f, 0, 1)],
          -Abs(blend(f, x, y)) >= blend(f, -Abs(x), -Abs(y)))


def supports():
    # An algebraic tangent check avoids differentiating at a ray break.
    # F(t)=(a+b*t)/sqrt(1+t^2). Multiply tangent minus F(u)
    # by s^3*r*(s*r+1+t*u)*(s+r); cancel (u-t)^2.
    t, u, s, r, a, b, f, x, y, k, p, q = Reals("t u s r a b f x y k p q")
    dom = [root(t, s), root(u, r)]
    z = s*r+1+t*u
    residual = (a+b*t)*s*(s+r)+(b-a*t)*(t+u)*z
    prove("tangent factorization", dom,
          (((a+b*t)*s*s+(b-a*t)*(u-t))*r-(a+b*u)*s**3)*z*(s+r)
          == (u-t)**2*residual)
    prove("support factor", dom, And(z > 0, 2*z <= (s+r)**2))
    prove("factor bound", [p >= 0, k >= 0, inside(q,0,k), a >= 0, a*a <= k*k,
          x >= 0, x*x >= p*p*k*k], x >= p*(q+a)/2)
    prove("multiply factor", [p >= 0, s+r > 0, 2*z <= (s+r)**2, x >= p*(s+r)/2],
          x*(s+r)-p*z >= 0)
    for m in (1, 2, 8):
        pieces = [(m+1, m-1, 0, 1), (m+1, 1-m, 0, Q(1,m)),
                  (m-1, 1+m, Q(1,m), 1)] if m > 1 else [(1,1,0,1),(1,0,0,H)]
        for A, B, l, h in pieces:
            prove("support across one piece", [inside(t,l,h), inside(u,l,h)],
                  And(A+B*t >= 0, Or(B >= A*t,
                      (A+B*t)**2*(1+t*t) >= (A*t-B)**2*(t+u)**2*(1+h*h))))
    prove("diagonal debit", [inside(t,H,1), inside(u,H,1),
          s >= 1, r >= 1, s*s == 1+t*t],
          2*t*(t+u) <= s**3*r*(s+r))
    prove("tangent to secant debit", [inside(f,0,1), t == blend(f,x,y), k >= 0,
          p <= s + a*(x-t)+k*(x-t)**2/2, q <= s + a*(y-t)+k*(y-t)**2/2],
          blend(f,p,q)-k*(y-x)**2/8 <= s)
    prove("wall rail", [root(t,s)], (1+t)/(2*s) == H+t*(1+s-t)/(2*s*(1+s)))
    prove("wall coefficient decreases", dom + [t <= u],
          (1+s-t)*r*(1+r) >= (1+r-u)*s*(1+s))
    prove("moving cuts", [a <= b, k >= 0, inside(t,0,2*u), 4*k*u <= b-a],
          inside(a+k*t, a, b-k*t))
    prove("square root enclosure", [k >= 0, x >= 0, k*k <= p, p+1 <= (k+1)**2,
          inside(x*x,p,p+1)], inside(x,k,k+1))

def intervals():
    x, y, X, Y, a, b, e, g, i, j, l, r, p, q, f = Reals("x y X Y a b e g i j l r p q f")
    prove("fold", [inside(x,H,e-H)], inside(low(x,e-x),H,e/2))
    prove("height reflection", [], (e-x)-(e-y) == -(x-y))
    prove("fixed lines", [inside(y,a,b), b-H <= g, g <= a+H], Abs(g-y) <= H)
    # On a single cell the endpoint of an aligned chord never crosses
    # the interior of a density interval except in a single affine piece.
    def clamp(z):
        return high(l, low(r,z))
    prove("aligned primitives", [a <= b, l <= r, inside(f,0,1),
          Or(b <= l, And(l <= a,b <= r), r <= a)],
          clamp(blend(f,a,b)) == blend(f,clamp(a),clamp(b)))
    prove("aligned clipping", [l <= r, x <= y],
          clamp(y)-clamp(x) == high(0,low(y,r)-high(x,l)))
    prove("omit negative lengths", [p >= 0, q >= 0, l <= r],
          p*(low(r,y)-high(l,x)) <= p*high(0,low(r,y)-high(l,x)))
    # At a fixed level the portion of a run crossing the common core
    # is exactly the running-minimum test (induct over successive cells).
    prove("successive levels", [], (i <= low(p,q)) == And(i <= p,i <= q))
    prove("extension concavity", [p >= q, inside(f,0,1)],
          low(p*blend(f,x,y),q*blend(f,x,y)) >= blend(f,low(p*x,q*x),low(p*y,q*y)))
    prove("split one density", [inside(i,0,p)], (p-i)*x+i*x == p*x)
    prove("recombine at knot", [a <= b, b <= e, x <= y],
          high(0,low(y,b)-high(x,a))+high(0,low(y,e)-high(x,b))
          == high(0,low(y,e)-high(x,a)))
    prove("disk cell", [inside(x,a,b), inside(y,l,r)], And(
          Abs(x-X) <= high(Abs(a-X),Abs(b-X)), Abs(y-Y) <= high(Abs(l-Y),Abs(r-Y))))
    prove("disk correction", [inside(e,0,H), x*x+y*y <= (H-e)**2, Abs(p) <= e],
          And((x+p)**2+y*y <= H*H, x*x+(y+p)**2 <= H*H))
    prove("diameter cost", [e > 0, p >= 0], (x+e-(x-e))*(p/(2*e)) == p)
    prove("density rounding", [p >= 0, q >= p, l <= r, x <= l, r <= y],
          p*(r-l) <= q*(y-x))


def neighbors():
    x, y, a, b, s, r, u, v, t, w, l, h, i, j, k = Reals("x y a b s r u v t w l h i j k")
    prove("center exclusion", [x*x+y*y < 1], (x/2)**2+(y/2)**2 < H*H)
    prove("preserved radius", [], (x*a+y*b)**2+(y*a-x*b)**2 == (x*x+y*y)*(a*a+b*b))
    prove("tile radius", [Abs(u) <= H, Abs(v) <= H, x*x+y*y == u*u+v*v],
          And(x*x+y*y <= H, Abs(x) < Q(3,4), Abs(y) < Q(3,4)))
    prove("payer diameter", [x*x+y*y <= H, u*u+v*v <= H], (x-u)**2+(y-v)**2 <= 2)
    prove("box separation", [inside(x,l,h), inside(y,i,j)], inside(Abs(x-y),
          high(0,high(l-j,i-h)),high(Abs(l-j),Abs(h-i))))
    prove("axis support", [Abs(a) <= 1, Abs(b) <= 1, r*r == 1+b*b, r > 0,
          s*s == 1+a*a, s > 0], And(Abs(1+a*b) == 1+a*b,
          (1+a*b)**2+(a-b)**2 == s*s*r*r, s*r <= 1+a*b+Abs(a-b)))
    prove("rounded separation threshold", [0 <= a, a <= s, 0 < r, r <= b,
          0 <= u, u <= v, s*r <= v, 2*w < a+high(a,u/b)], 2*w < s+v/r)
    # A separating direction in one quadrant of the first frame
    # has coordinates proportional to (1-t,t). Of the two normal
    # projections in the second frame only one can change sign.
    prove("common quadrant", [inside(t,0,1), a >= 0, b >= 0, a+b > 0],
          And(a*(1-t)+b*t >= 0, (a*t-b*(1-t) >= 0) == (t >= b/(a+b)),
              a*b/(a+b)-b*(1-b/(a+b)) == 0))
    prove("quadrant coordinates", [x >= 0, y >= 0, x+y > 0],
          And(inside(y/(x+y),0,1), (x+y)*(1-y/(x+y)) == x))
    # Interpolate strict projection overlap on each half of that
    # quadrant, with the same sign rule as the selector knots.
    prove("all separating directions", [inside(t,0,1), Abs(x) < u, Abs(y) < v],
          Abs(blend(t,x,y)) < blend(t,u,v))
    # A wall hit at (u,v) to the right of the interior test point (w,v).
    dom = [Abs(t) <= 1, s >= 1, s*s == 1+t*t, w <= u, Abs(u+t*v) <= s/2,
           Abs(v-t*u) <= s/2]
    prove("leftward test", dom + [w+t*v >= -s/2,
          If(t >= 0, v-t*w <= s/2, v-t*w >= -s/2)],
          And(Abs(w+t*v) <= s/2, Abs(v-t*w) <= s/2))
    prove("wall chord", dom + [t >= 0, v >= 0, 1-v >= (1+t)/(2*s), w >= -(1-t)/2],
          And(Abs(w+t*v) <= s/2, Abs(v-t*w) <= s/2))
    prove("product enclosure", [inside(x,l,h), inside(y,i,j)],
          And(x*y <= high(high(l*i,l*j),high(h*i,h*j)),
              x*y >= low(low(l*i,l*j),low(h*i,h*j))))
    prove("segment exclusion", [k >= s, Abs(v-t*x) > k/2], Abs(v-t*x) > s/2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from check import check_segments
    print(f"PASS {check_segments()} tagged segments across the eight boards")
    for group in (rules.symmetry, rules.subdivisions, rules.mixtures, rules.curvature,
                  rules.affine_rails, rules.chord_and_area, rays, supports, intervals, neighbors):
        group()
    print(f"PASS {rules.count} real inequalities for seven deletions")
