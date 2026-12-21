"""Sections 2–4 and Appendix A of the strip-measure preprint.

Use the basis AB, AD. The coefficient domain is [0,1]^2 for the contact
square and is contracted about (1/2,1/2) or (0,0) for the two witnesses.
No floating-point approximations or sampled parameters are used.
"""
from pathlib import Path
import sys

from z3 import And, Not, Or, Q, Reals

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six-deletions"))
import rules
from rules import prove, inside

t, a, b, x, y, u, v, i, j, h = Reals("t a b x y u v i j h")
P = Q(9, 10)
side = 1+t*t                 # squared length of AB and AD
A = 2-P*t
domain = [a > 3, b > 2, t > 0, t <= Q(1, 50), t < 10*(a-3), t < b-2]
K = domain + [inside(u,0,1), inside(v,0,1)]
X = A+t*u-v
Y = u+t*v


def coeffs(x, y):
    return (t*(x-A)+y, A-x+t*y)  # inverse coordinates multiplied by side


def contact(x, y):
    U, V = coeffs(x,y)
    return And(inside(U,0,side), inside(V,0,side))


def supports():
    prove("square metric", [], (X-A)**2+Y**2 == side*(u*u+v*v))
    U,V = coeffs(X,Y)
    prove("inverse", [], And(U == u*side,V == v*side))
    U,V = coeffs(x,y)
    prove("surjective", [], And(A*side+t*U-V == x*side, U+t*V == y*side))
    prove("support box and size", K, And(X > P, X < 3, X < a-1, Y >= 0, Y < 2,
          Y < b-1, side > 1, side < Q(101,100)**2))
    # Relax integer point indices to the union of the singleton 2 and
    # the ray [3,infinity). Both P supports use the corrected indices.
    other = Or(And(Or(x == P, x == a-P), Or(y == 1,y == b-1,y >= 2)),
               And(Or(y == P, y == b-P), Or(x == 1,x == a-1,x == 2,x >= 3)))
    prove("all possible weighted points", domain + [other, contact(x,y)],
          And(y == P, Or(x == 1,x == 2)))
    # i is ceil(a). The relaxed indices also check that the two
    # possible points have unique weights, including at integral a.
    prove("two local weights present", [a > 3,b > 2, i-1 < a,i >= a,
          Or(i <= 3,i >= 4)],And(2 <= i-2, 2 < a-1, 1 < b-1, b-P > P))
    prove("total available score", [a > 3,b > 2, i-1 < a,i >= a,j-1 < b,j >= b],
          (a-2)*(b-2)+(a-2*P)+(b-2*P)+8*Q(9,20)+(i-3)+(j-3)
          == a*b-(a+1-i)-(b+1-j))
    prove("0.9 section", domain, contact(x,P) == inside(x,1-t*t,2))
    left, right = 1+t/10-t*t, 2+t/10
    prove("full horizontal chord", domain, And(contact(x,1) == inside(x,left,right),
          left > 1, right < a-P, right-left == side, Not(contact(1,1))))
    prove("vertical chord clipped at 0.9", domain, And(P+t < b-P,
          And(inside(y,P,b-P),contact(1,y)) == inside(y,P,P+t)))
    # The cap section at height 1+h has width side*(1-h/t).
    prove("cap", domain + [h >= 0], And(contact(x,1+h),x >= 1,x <= a-1,1+h <= b-1)
          == And(h <= t, x >= left+t*h, t*x <= t*right-h))
    prove("linear cap width", domain + [inside(h,0,t)],
          And(t*(right-(left+t*h))-h == side*(t-h), left+t*h > 1))


def contractions():
    f = 1-t*t/4
    m = (1-f)/2
    prove("both contracted sides", domain, And(f > P, f < 1, f*f*side > 1,
          f*f*side < Q(101,100)**2))
    prove("concentric image is strictly inside", K,
          And(m+f == 1-m, 0 < m+f*u, m+f*u < 1, 0 < m+f*v, m+f*v < 1))
    prove("image about A stays in the square", K,
          And(inside(f*u,0,1), inside(f*v,0,1)))
    U,V = coeffs(1,P)
    for name,lo,hi in (("concentric",m,1-m),("about A",0,f)):
        prove(name+" retains (1,0.9) inside", domain,
              And(lo*side < U, U < hi*side, lo*side < V, V < hi*side))
        prove(name+" centre in the lower strip", domain,
              And(inside(A+(t-1)*(lo+hi)/2,1,a-1), inside((lo+hi)*(1+t)/2,0,1)))
    U,V = coeffs(2,P)
    prove("contact on AB and removed by concentric shrink", domain,
          And(U == P*side,V == 0,m > 0,m < 1-m,1-m < 1, P < f))
    prove("cuts BC and CD only after shrinking about A", domain,
          And(f < 1,t*f < 1,f*(1+t) > 1,0 < 1-t*f,1-t*f < f,0 < 1-f,1-f < t*f))
    prove("edge intersections in the shrunken basis", domain,
          And(0 < (1-f)/t, (1-f)/t < f, f+t*((1-f)/t) == 1,
              (1-t*f)+t*f == 1))
    # Contact contributes 1/2 before shrinking. The other three
    # contributions cannot increase on passing to a subset.
    bound = Q(9,20)+(side+t)/2+t*side/2
    prove("residual score", domain, And(bound == Q(19,20)+t+t*t/2+t**3/2,
          bound <= Q(242551,250000), bound < 1, bound+Q(1,2) > 1))


if __name__ == "__main__":
    supports()
    contractions()
    print(f"PASS contact square and both shrinkings, {rules.count} real implications")
