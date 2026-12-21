"""Real arithmetic between SquareSections.LocalChecks and verify.py.

The sorted frame, physical projection, two square frames, ramp integral,
eight-corner theorem, and reflection are in Lean. This file checks the
coordinate inequalities on arbitrary real inputs. No sampled orientations.
"""
from pathlib import Path
import sys

from z3 import Abs, And, If, Or, Q, Reals

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six-deletions"))
import rules
from rules import high, inside, low, prove

eps = Q(1, 1000)


def phases():
    a, b, c, v, z, h, d, x, y, w, r, s = Reals("a b c v z h d x y w r s")
    dom = [0 <= c, c <= b, b <= eps, a >= b, a*a+b*b+c*c == 1]
    prove("flat normal", dom, And(a > 1-eps, a <= 1, b+c <= 2*eps, 1-a <= 2*eps*b))
    # d is j/100-h. v is fixed throughout the comparison of both ends.
    near = [inside(d,-5*eps,5*eps), inside(a,1-eps,1),
            inside(c,0,b), b <= eps, 1-a <= 2*eps*b, inside(v,0,1)]
    prove("interior planes", near+[inside(z,d+10*eps,d+1-10*eps)],
          And(b+c <= z, z <= a, 2*Abs(z-(a+b+c)/2) <= a-b-c))
    def ramp(x):
        return high(0,x)
    def delta(x):
        return ramp(x)+ramp(x-a-b)-ramp(x-a)-ramp(x-b)
    prove("interior area", near+[inside(z,b+c,a)], delta(z-c*v) == b)
    prove("both endpoint fibers", near,
          And(delta(d-c*v)+delta(d+1-c*v) >= (1-2*eps)*b,
              delta(d-c*v) >= 0, delta(d+1-c*v) >= 0))
    prove("phase zero", near+[d <= 0], delta(d+1-c*v) >= (1-2*eps)*b)
    prove("no tilt", [inside(d,-5*eps,5*eps)],
          And(Or(inside(d,0,1),inside(d+1,0,1)),Or(d>0,inside(d+1,0,1))))
    prove("discard a level", [a >= 0,b >= 0], delta(x) >= 0)
    prove("adjacent endpoint weights", [x >= 0,y >= 0,w >= 0, r >= w,s >= w],
          r*x+s*y >= w*(x+y))
    prove("phase in ticks", [inside(a,0,1), b >= 0, w >= 0, s >= 0,
          r+998*w/1000+s >= 100000, s <= 100000, x >= b*(r+998*w/1000)],
          2*x/100000 >= 2*a*b*(1-s/100000))
    # The phase intervals are closed, including both nearest-height ties.
    prove("nearest phase", [inside(h,0,2), x <= 100*h+Q(1,2), 100*h+Q(1,2) < x+1],
          And(-1 < x, x < 201, inside(x/100-h,-5*eps,5*eps)))


def moments():
    x, c, u, y, d, v, p, q, m, z, k, l = Reals("x c u y d v p q m z k l")
    # x=z-x0 and y=z-X. Use an active interval [0,u] at the
    # support point. Lean integrates the affine function even outside
    # that point. This also proves that the x slope is nonpositive.
    active = [c >= 0, u == If(x <= 0,0,If(x >= c,1,x/c))]
    prove("active part", active+[inside(v,0,1)],
          And(inside(u,0,1), Or(v > u,v <= 0,x-c*v >= 0), Or(v <= u,x-c*v <= 0)))
    P, R = high(x,0), high(x-c,0)
    diff = P*P-R*R
    prove("positive slope support", active+[c > 0], And(
          diff == c*(2*u*x-c*u*u), 2*(R-P) == -2*c*u, 2*c*R-diff == -c*c*u*u))
    prove("support evaluated", active+[c > 0],
          c*diff+2*c*(R-P)*(x-y)+(2*c*R-diff)*(d-c) == c*c*(2*u*y-d*u*u))
    prove("zero slope support", active+[c == 0],
          And(2*u*x == 2*P, 2*P-If(x > 0,2*(x-y)+d,0) == 2*u*y-d*u*u))
    prove("suffix moments", [], z*z-2*x*z+x*x == (z-x)**2)
    prove("inactive suffix", [z <= x], high(z-x,0) == 0)
    prove("active suffix", [z > x], high(z-x,0) == z-x)
    prove("integer rounding", [q > 0,k*q <= p, p <= l*q], inside(p/q,k,l))
    prove("upper rounded orientation", [p <= 0,x <= y], m+p*y <= m+p*x)
    prove("lower rounded orientation", [x <= y], high(z-x-d*v,0) >= high(z-y-d*v,0))


def boxes():
    a,b,c,h,z,r,s,u,A,B,C,H,L,M,D,R,V,W = Reals("a b c h z r s u A B C H L M D R V W")
    dom = [0 <= c, c <= b, b <= a, a*a+b*b+c*c == 1, h >= 0, 2*h+a+b+c <= 5]
    prove("initial box", dom, And(b <= Q(71,100), c <= Q(58,100), h <= 2,
          2*b*b+c*c <= 1, a > 0))
    prove("box disk", [inside(b,0,Q(71,100)),inside(c,0,Q(58,100))], b*b+c*c < 1)
    prove("tighten and split", [inside(b,L,B),inside(c,M,C),b >= c],
          And(inside(b,high(L,M),B),inside(c,M,low(B,C)),Or(b <= r,r <= b)))
    prove("orientation enclosure", dom + [inside(b,L,B),inside(c,M,C),L >= 0,M >= 0,
          A >= 0,A*A >= 1-L*L-M*M,R >= 0,R*R <= 1-B*B-C*C],
          inside(a,high(L,R),low(1,A)))
    prove("discard by height", [h <= H,r <= a,s <= b,u <= c,2*H+a+b+c <= 5],
          2*h+r+s+u <= 5)
    # Cauchy by completing squares. The floor root is used only at
    # the midpoint, independently of the two endpoint roundings.
    prove("tangent identity", [],
          2*(1-u*a-r*b-s*c) == (u-a)**2+(r-b)**2+(s-c)**2
          + (1-u*u-r*r-s*s)+(1-a*a-b*b-c*c))
    # V,W are the two squared norms, U,R,D the three coordinate products.
    U, = Reals("U")
    prove("upper tangent U", [V <= 1,W == 1,
          2*(1-U-R-D) == (u-a)**2+(r-b)**2+(s-c)**2+(1-V)+(1-W)],
          U <= 1-R-D)
    prove("product P", [b >= 0,r >= 0,u*a <= 1-r*b-s*c],
          u*a*b <= b*(1-s*c)-r*(2*r*b-r*r))
    prove("product sign", [inside(D,0,1),M >= V], (1-D)*V <= (1-D)*M)
    prove("corner scale", [R > 0,u > 0,R*u*V >= 2*(100000-D)*W],
          V/(100000*R) >= 2*(1-D/100000)*W/(R*R*R)/(u/R))
    prove("corner rounding", [L <= a,M <= b,c <= C,h <= H],
          L+M-C-H <= a+b-c-h)


def depth():
    a,b,c,h,z,A,B,C,H,L,M,F,R,D,r,s,U,V = Reals("a b c h z A B C H L M F R D r s U V")
    dom = [inside(a,F,A),inside(b,L,B),inside(c,M,C),F >= 0,L >= 0,M >= 0,
           C <= Q(58,100),B <= Q(71,100)]
    prove("level depth", dom+[h <= H,D >= 0,2*low(z-H,h+F+L+M-z) >= D,
          inside(s,h,H)], 2*Abs(z-(s+(a+b+c)/2)) <= a+b+c-D)
    prove("disabled depth", dom+[A <= 1], a+b+c < 10)
    prove("flat test", dom+[F >= Q(9,10),D >= 2*(B+C)],
          And(a >= Q(9,10),a+b+c-D <= a-b-c))
    prove("aligned test", dom+[2*A*C <= L*(1-C*C), R > 0,R*R <= 1-C*C,
          D*R >= 2*(A*B+C*(1-M*M))],
          And(R*R <= 1-c*c, 2*a*c <= b*(1-c*c), 2*(a*b+c*(1-c*c)) <= D*R))
    prove("diagonal feasibility", dom+[(B+C)*(1+2*C*C) <= 4*M,
          2*A*A*(B+C)**2 <= 2-(B+C)**2, 2*R*R <= 2-(B+C)**2],
          And((b+c)*(1+2*c*c) <= 4*c, 2*(a*(b+c))**2 <= 2-(b+c)**2,
              2*R*R <= 2-(b+c)**2))
    prove("first numerator", dom, high(a*(b+c),b-c) <= high(A*(B+C),B-M))
    prove("other numerators", dom, And(high(1-b*(b+c),a) <= high(1-L*(L+M),A),
          high(1-c*(b+c),a) <= high(1-M*(L+M),A)))
    prove("weighted numerators", [inside(a,0,A),inside(r,0,R),inside(s,0,U),inside(b,0,B)],
          a*r+b*s <= A*R+B*U)


if __name__ == "__main__":
    for group in (phases, moments, boxes, depth):
        group()
    print(f"PASS {rules.count} real inequalities for the one-cube replay")
