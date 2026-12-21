"""Algebraic witnesses for Slicing.Checks.pair and Slicing.Checks.third.

Normalized angles and frames come from Sites.fold and Sites.directions.
A label is min(|cos|, |sin|). In all queries the unbound variables are
arbitrary reals. Each domain has to be satisfiable before testing its
implication. See README.md for the formulas defining each Lean Trace.
"""
from pathlib import Path
import sys

from z3 import Abs, And, If, Or, Q, Reals

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six-deletions"))
import rules
from rules import high, inside, low, prove

H = Q(1, 2)
BAND = Q(34, 100)
D = Q(146, 100)
WALL = Q(752, 1000)
SEP = Q(73, 100)
RATE = 16
c, s, x, y, u, v, a, b, g, d, h, r, z = Reals("c s x y u v a b g d h r z")
unit = [c*c+s*s == 1]
root = [h > 0, 4*h*h == 3]
frames = [(1,0),(h,H),(H,h)]


def label(x, y):
    return low(Abs(x),Abs(y))


def frame():
    prove("folded angle", unit + [u >= 0, u*u <= H, u*u*(1-u*u) == s*s*c*c],
          And(u == label(c,s), u <= Q(708,1000)))
    prove("rotation and transverse coordinates", unit,
          And((c*x-s*y)**2+(s*x+c*y)**2 == x*x+y*y,
              c*(c*x-s*y)+s*(s*x+c*y) == x,
              -s*(c*x-s*y)+c*(s*x+c*y) == y))
    prove("probe has prescribed distance from centre", unit,
          And(((c*x-s*y)-(c*x-s*z))**2+((s*x+c*y)-(s*x+c*z))**2 == (y-z)**2,
              ((c*y-s*x)-(c*z-s*x))**2+((s*y+c*x)-(s*z+c*x))**2 == (y-z)**2))
    prove("radius and inscribed disk", [Abs(x) <= H, Abs(y) <= H], x*x+y*y <= H)
    prove("probe belongs to the open tile", [x*x+y*y <= BAND*BAND],
          And(Abs(x) < H, Abs(y) < H))
    # In either longitudinal coordinate the two displacements from
    # the centres have length at most 1/sqrt(2).
    prove("interaction length", [inside(a,0,Q(708,1000)),inside(b,0,Q(708,1000)),
          RATE*Abs(g) < Abs(a-b)], Abs(g) < Q(443,10000))
    prove("Cauchy identity", [], (a*x+b*y)**2+(a*y-b*x)**2 == (a*a+b*b)*(x*x+y*y))
    prove("dot bound", [u >= 0,v >= 0, a*a+b*b <= (u*v)**2], a <= u*v)
    prove("addition identity", [], (a+x)**2+(b+y)**2 ==
          (a*a+b*b)+(x*x+y*y)+2*(a*x+b*y))
    prove("triangle sum", [a <= u,b <= v,x <= y], a+b+2*x <= u+v+2*y)
    prove("centre distance", [u >= 0,u*u == H,Abs(g) < Q(443,10000)],
          And(2*u+Abs(g) < D, u+Abs(g) < WALL))
    prove("wall normal distance", [x*x+y*y <= H, a <= 0, (a-b)**2 <= g*g,
          Abs(g) < Q(443,10000)], b+x < WALL)


def supports():
    # Normalize a separating linear form. A component pair of the
    # normalized normal n in a tile's frame is (u,v).
    prove("normalization", [r > 0, r*r == x*x+y*y],
          And((x/r)**2+(y/r)**2 == 1, (x/r)*r == x, (y/r)*r == y))
    prove("support projection", [u == c*a+s*b,v == c*b-s*a],
          a*(c*x-s*y)+b*(s*x+c*y) == u*x+v*y)
    prove("positive rescaling", [r > 0], And(Abs(c*r) == Abs(c)*r,
          (x <= y) == (r*x <= r*y)))
    prove("unit local normal", unit + [x*x+y*y == 1, u == x*c+y*s, v == y*c-x*s],
          And(u*u+v*v == 1, x == c*u-s*v, y == s*u+c*v))
    # For two unit directions separated by a rotation (u,v) the smaller
    # coordinate increases by at most min(|u|,|v|), in either order.
    prove("product contraction", [Abs(c) <= 1,Abs(u) <= 1],
          Abs(c*u) <= low(Abs(c),Abs(u)))
    # a,b and u,v stand for the absolute components of the two factors.
    # Bound the real and imaginary parts by products before taking the min.
    prove("component triangle", [], And(Abs(x+y) <= Abs(x)+Abs(y),
          Abs(x-y) <= Abs(x)+Abs(y)))
    prove("change of axes", [x <= low(a,u)+low(b,v),y <= low(b,u)+low(a,v)],
          low(x,y) <= low(a,b)+low(u,v))
    prove("inverse change of axes", unit + [a == c*u-s*v,b == s*u+c*v,u*u+v*v == 1],
          And(c == a*u+b*v,s == b*u-a*v, label(u,-v) == label(u,v)))
    prove("label difference", [Abs(a-z) <= u,Abs(b-z) <= v],
          Abs(a-b) <= u+v)
    # For the maximizing corner choose signs of the two components.
    # For a minimizing corner apply the same calculation to -n.
    X = If(u >= 0,H,-H)
    Y = If(v >= 0,H,-H)
    deficit = (Abs(u)+Abs(v))/2-u*x-v*y
    prove("support vertex", [u*u+v*v == 1,Abs(x) < H,Abs(y) < H],
          And(u*X+v*Y == (Abs(u)+Abs(v))/2,deficit > 0,
              deficit >= label(u,v)*(Abs(X-x)+Abs(Y-y))))
    prove("projection onto the transverse axis", [Abs(c) <= 1,Abs(s) <= 1],
          Abs(c*x+s*y) <= Abs(x)+Abs(y))
    # For a wall the chosen normal is axial, the label and its transverse
    # coefficient are zero. The supporting half-plane is strict outside.
    prove("axial separator", [Or(And(x == 0,Abs(y) == 1),And(y == 0,Abs(x) == 1))],
          label(x,y) == 0)
    prove("midpoint between supports", [b <= u], And(b <= (b+u)/2,(b+u)/2 <= u))
    prove("separation slack", [a < b,b <= z,z <= u,u < v],
          And(a < z,z < v,(b-a)+(v-u) <= v-a))


def corrections():
    # For fixed transverse y the normal coordinate is c*x+s*y.
    # The cut is (z-s*y)/c for c!=0 and arbitrary for c=0.
    left, right = c*x+s*y, c*u+s*y
    prove("scan normal", unit + [a*a+b*b == 1],
          And((a*c+b*s)**2+(b*c-a*s)**2 == 1,
              a*(c*x-s*y)+b*(s*x+c*y) == (a*c+b*s)*x+(b*c-a*s)*y,
              a*(c*y-s*x)+b*(s*y+c*x) == (b*c-a*s)*x+(a*c+b*s)*y))
    prove("separator crossing", [left < z,z < right],
          And(c != 0,low(x,u) < (z-s*y)/c,(z-s*y)/c <= high(x,u),
              right-left == Abs(c)*Abs(x-u)))
    # u,v are the two transverse coefficients. x,z are the ordinates
    # of their supporting vertices, a the weighted mean ordinate.
    prove("mean of vertices", [u >= 0,v >= 0,0 < d,d <= u+v,
          a*(u+v) == u*x+v*z],
          d*Abs(y-a) <= u*Abs(y-x)+v*Abs(y-z))
    prove("mean exists", [u >= 0,v >= 0,0 < d,d <= u+v],
          (u+v)*((u*x+v*z)/(u+v)) == u*x+v*z)
    prove("slacks control transverse distance", [d*Abs(y-a) <= x+z,
          x <= b, z <= h, b+h <= Abs(c)*g], d*Abs(y-a) <= Abs(c)*g)
    # The peak radius is W/16. This quadratic majorant of |c| has
    # constant sum on each pair of perpendicular directions.
    W = Q(1,3)+Q(3,4)*c*c
    prove("radius majorant", [], And(W > 0,W >= Abs(c)))
    prove("linear correction", [d > 0,g >= 0,r > 0,Abs(c) <= RATE*r,
          d*Abs(y-a) <= Abs(c)*g],
          d <= d*high(0,1-Abs(y-a)/r)+RATE*g)
    prove("perpendicular cost", unit,
          (W+Q(1,3)+Q(3,4)*s*s)/RATE == Q(17,192))
    prove("six costs", root + [x*x+y*y == 1],
          sum((Q(1,3)+Q(3,4)*k*k)/RATE for C,S in frames
              for k in (C*x+S*y, -S*x+C*y)) == Q(17,64))


def bands():
    # On a pair of tiles use the intersection of the two closed bands.
    # A reversed interval is empty, a singleton has zero area.
    lo, hi = high(x-BAND,y-BAND),low(x+BAND,y+BAND)
    prove("kept intersection", [],
          And(inside(z,lo,hi) == And(Abs(z-x) <= BAND,Abs(z-y) <= BAND),
              high(0,hi-lo) == high(0,2*BAND-Abs(x-y))))
    # Two neighboring directions 30 degrees apart already give total
    # width >= .60. Use the sector with the vector between them.
    prove("thirty-degree sector", root + [x >= 0,y >= 0,h*y <= H*x,x*x+y*y <= D*D],
          y+(H*x-h*y) <= Q(76,100))
    prove("two bands", [Abs(x)+Abs(y) <= Q(76,100)],
          high(0,2*BAND-Abs(x))+high(0,2*BAND-Abs(y)) >= Q(3,5))
    axes = [(C,S) for C,S in frames] + [(-S,C) for C,S in frames]
    # Check both the coverage by sectors modulo a half-turn and that
    # consecutive projections transform like the reference sector.
    sectors = []
    for (C,S),(U,V) in zip(axes,axes[1:]+[(-1,0)]):
        X,Y = C*x+S*y,-S*x+C*y
        prove("adjacent projections", root, And(X*X+Y*Y == x*x+y*y,
              -V*x+U*y == h*Y-H*X))
        for sign in (-1,1):
            sectors.append(And(sign*X >= 0,sign*Y >= 0,h*sign*Y <= H*sign*X))
    prove("six sectors and reversals", root, Or(*sectors))
    prove("wall band and exterior probes", [r >= 0],
          And((x+BAND)-(x-BAND) >= Q(3,5),-1 < r, r+1 > 0,
              inside(z,x-BAND,x+BAND) == (Abs(z-x) <= BAND)))


def exclusion():
    # In the coordinates of any retained line two different kept
    # centres are separated by >.73 in longitudinal projection.
    prove("projected separation", [Abs(u-y) <= BAND,Abs(v-y) <= BAND,
          (x-z)**2+(u-v)**2 >= 1], Abs(x-z) > SEP)
    prove("no third tile between centres", [Abs(x-z) <= D,Abs(b-x) > SEP,Abs(b-z) > SEP],
          Or(b < low(x,z),b > high(x,z)))
    # A kept wall requires an axial scan. Orient increasing x into
    # the board. The other end follows by reflecting x in L/2.
    L = r
    prove("walls outside tile interval", [inside(x,H,L-H),inside(z,H,L-H)],
          And(-1 < low(x,z),L+1 > high(x,z)))
    prove("no tile or opposite wall before first centre", [inside(x,H,L-H),
          x <= WALL,inside(z,H,L-H),Abs(x-z) > SEP],And(z > x,L+1 > x))
    prove("reversed wall", [inside(x,H,L-H)],
          And(inside(L-x,H,L-H), L-(L+1) == -1, L-(-1) == L+1,
              Abs((L-x)-(L-z)) == Abs(x-z)))


if __name__ == "__main__":
    frame()
    supports()
    corrections()
    bands()
    exclusion()
    print(f"PASS six slicing directions, {rules.count} real implications")
