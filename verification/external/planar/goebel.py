"""The staircase, central grid, layers, and two one-parameter motions.

A tile with coordinates in a closed unit cell is contained by the weak
inequalities. Disjointness is tested with strict interior inequalities.
Integer indices are relaxed to reals with unit separation at distinct
levels. Every query checks the domain is nonempty before proving its claim.
"""
from itertools import product
from pathlib import Path
import sys

from z3 import Abs, And, Or, Q, Reals

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six-deletions"))
import rules
from rules import prove

H = Q(1, 2)
p, a, b, S, M = Reals("p a b S M")
root = [p > 0, 2*p*p == 1]             # p = 1 / sqrt(2)
board = root + [a >= 1, b >= 1, b*p > a-1, b*p < a+1, S == a+1+b*p,
                M <= S, S < M+1, Or(M <= a, M >= a+1)]         # M = floor(S)
x, y, u, v, i, j, k, t, r, z = Reals("x y u v i j k t r z")


def frame(L, U, V):
    return [x == L/2 + (U+V)*p, y == L/2 + (U-V)*p]


def fits(L):
    return And(x >= 0, x <= L, y >= 0, y <= L)


def symmetries():
    # Half-turn for the NE elbow, axis exchange for a column, and
    # a quarter-turn for the other four choices in the 65-tile packing.
    c, s, X, Y = Reals("c s X Y")
    pos = [c*c+s*s == 1, x == X+c*u-s*v, y == Y+s*u+c*v]
    prove("half turn", pos, And(-x == -X+c*(-u)-s*(-v), -y == -Y+s*(-u)+c*(-v)))
    prove("axis exchange negates the angle", pos,
          And(y == Y+c*v-(-s)*u, x == X+(-s)*v+c*u))
    prove("quarter turn about board centre", pos,
          And(y == Y+c*v-s*(-u), S-x == S-X+s*v+c*(-u)))
    prove("isometries preserve proximity and local bounds", [],
          And((x-X)**2+(y-Y)**2 == (y-Y)**2+((S-x)-(S-X))**2,
              (x-X)**2 == (-x-(-X))**2, Abs(-u) == Abs(u),
              Abs(-v) == Abs(v), Abs(-s) == Abs(s)))
    prove("opposite walls of translated box", [x >= X,x <= X+S,y >= Y,y <= Y+S],
          And(-x >= -(X+S), -y >= -(Y+S), S-x >= S-(X+S), S-x <= S-X))


def construction():
    prove("staircase depth and floor", board, And(S > 2*a, M >= a+1))
    stairs = board + [i >= 1, j >= 1, i+j <= a+1, x >= i-1, x <= i, y >= j-1, y <= j]
    prove("southwest tile", stairs, And(fits(S), x <= a, y <= a, x+y <= S-b*p,
                                       x < S-a, y < S-a))
    prove("adjacent grid cells", [j >= i+1, x > j-1], x > i)
    # The four distances to the corners in the 1-norm separate the
    # central block from all reflected copies of the staircase.
    grid = board + frame(S, u, v) + [Abs(u) < b/2, Abs(v) < b/2]
    prove("grid indices", [b >= 1, t >= 0, t <= b-1, Abs(u-(t+H-b/2)) < H],
          Abs(u) < b/2)
    prove("orthogonal frame", root + frame(S, u, v),
          And((x+y-S)*p == u, (x-y)*p == v, (x-S/2)**2+(y-S/2)**2 == u*u+v*v))
    prove("closed grid", board + frame(S, u, v) + [Abs(u) <= b/2, Abs(v) <= b/2], fits(S))
    prove("grid and four staircases", grid,
          And(*(X+Y > a+1 for X in (x, S-x) for Y in (y, S-y))))
    # For layer k>0 the old board ends at B-1. Use depth indices from 0.
    B = S+k
    layer = board + [k >= 1, t >= 0, t <= M+k-1, x >= B-t-1, x <= B-t,
                     y >= B-1, y <= B]
    prove("top layer and transposed right layer", layer,
          And(fits(B), B >= M+k, B < M+k+1,
              Or(t < 1, x <= B-1)))
    prove("interior of new layer excludes old board", layer + [y > B-1],
          y > S+(k-1))
    prove("top and right interiors separate", [t >= 1, y < B-t], y < B-1)
    # Coordinates in Selection count predecessors. The old NE elbow
    # reaches x=S-j-1/2 and y=S-i-1/2. Beyond it, predecessor t>=j
    # comes from the right wall of layer t-j+1, at depth i+layer.
    arm = board + [i >= 0, j >= 0, i+j+1 == a, k >= 0]
    prove("nominal centres of elbow tiles", arm,
          And(i+1-H == i+H, j+1-H == j+H,
              -(S-j-H) == -(i+1+b*p)-H, -(S-i-H) == -(j+1+b*p)-H))
    prove("SW and old NE predecessors", arm + [t >= 0, t <= i-1],
          And(i-t >= 1, i-t+j+1 <= a+1, i+H-(t+1) == i-t-H,
              S-i-H+(t+1) == S-(i-t-H)))
    n = t-j+1
    prove("NE right predecessor, top by exchange", arm + [t >= j, t <= j+k-1],
          And(n >= 1, n <= k, i+n >= 1, i+n <= M+n-1,
              S+n-H == S-j-H+(t+1), S+n-(i+n)-H == S-i-H))
    prove("pivots, grid and number selected", arm + [t >= 0, t <= b-1, r >= 0, r <= b-1],
          And(S-j-1 == i+1+b*p, S-i-1 == j+1+b*p,
              1+i+j+1+(j+k)+(i+k)+b == 2*a+b+2*k, S == i+j+2+b*p))
    prove("floor for 65", root, And(8 <= 5+5*p, 5+5*p < 9))


def rigidity_65():
    # Each pair of elbows pins a row and a column. Quarter-turn exchanges
    # u and v with one sign change, so the other family pins u-levels.
    stair = {(i,j) for i in range(1,5) for j in range(1,6-i)}
    assert all(i+j <= 4 or (i+j == 5 and abs(i-j) >= 1) for i,j in stair)
    corners = list(product((-1,1), repeat=2))
    full = {(X,Y,i,j) for X,Y in corners for i,j in stair}
    grid = set(product(range(-2,3), repeat=2))
    fixed = [set(),set()]
    diagonal = [set(),set()]
    for i,level in enumerate((-2,-1,1,2), 1):
        j = 5-i
        prove("65 margin", root, Abs(level-(i-j)*p) <= Q(293,1000))
        selected = set()
        for X,Y,I,J in ((-1,-1,i,j),(1,1,j,i)):
            # The signs specify the corner. I,J count cells inwards.
            row = {(X,Y,m,J) for m in range(1,I+1)}
            column = {(X,Y,I,m) for m in range(1,J+1)}
            selected.update(row | column)
            for axis,arm in enumerate((row,column)):
                fixed[axis].update(arm)
                fixed[1-axis].update((B,-A,n,m) for A,B,m,n in arm)
        line = {(U,level) for U in range(-2,3)}
        assert selected <= full and line <= grid and len(selected)+len(line) == 13
        diagonal[0].update(line)
        diagonal[1].update((-V,U) for U,V in line)
    assert fixed[0] == fixed[1] == full and len(full) == 40
    assert len(grid) == 25
    assert diagonal[0] & diagonal[1] == {(U,V) for U,V in grid if U*V != 0}
    assert len(diagonal[0] & diagonal[1]) == 16
    assert len(diagonal[0] ^ diagonal[1]) == 8
    assert grid - diagonal[0] - diagonal[1] == {(0,0)}
    prove("quarter turn", root + frame(S, u, v),
          And((y+(S-x)-S)*p == -v, (y-(S-x))*p == u))


def slide():
    # Only the row at v=0 moves. A distinct row has a disjoint v-interior.
    prove("untouched rows", [Abs(v) < H, Abs(r) >= 1], Abs(v-r) > H)
    moving = root + [S == 5+5*p, Abs(z) <= p-H, Abs(u-z) < 5*H,
                     Abs(v) < H] + frame(S, u, v)
    prove("sliding row stays inside", root + [S == 5+5*p, Abs(z) <= p-H,
          Abs(u-z) <= 5*H, Abs(v) <= H] + frame(S, u, v), fits(S))
    # If i+j<=4, depth is at most four. If i+j=5 the integer
    # difference is odd and |i-j|>=1.
    prove("sliding clearance", moving,
          And(x+y > 4+p, 2*S-x-y > 4+p, S+x-y > 5, S+y-x > 5,
              Abs(x-y) < p))
    prove("nearest staircase vertices", root + [x <= i, y <= j, Abs(x-y) <= p,
          Or(i+j <= 4, And(i+j == 5, Abs(i-j) >= 1))], x+y <= 4+p)


def eight():
    c, s, h, w = Reals("c s h w")
    trig = root + [c*c+s*s == 1, c >= s, s >= 0, S == 2+2*p*c]
    d = (c+s)/2
    prove("two orthonormal edges", trig, And(c+s <= 2*p, c > 0, S >= 3,
          (c*h-s*w)**2+(s*h+c*w)**2 == h*h+w*w))
    for A,B in product((-1,1), repeat=2):
        pos = trig + [Abs(h) <= H, Abs(w) <= H, u == A*d+c*h-s*w,
                      v == B*d+s*h+c*w]
        prove("quadrant and supports", pos, And(A*u >= 0, B*v >= 0,
              Abs(A*u-B*v) <= c, A*u+B*v <= 2*c+s))
        prove("distinct open quadrants", pos + [Abs(h) < H, Abs(w) < H],
              And(A*u > 0, B*v > 0))
    prove("all four corner squares", trig + frame(S, u, v) +
          [Abs(Abs(u)-Abs(v)) <= c, Abs(u)+Abs(v) <= 2*c+s],
          And(fits(S), *(Or(X >= 1, Y >= 1) for X in (x,S-x) for Y in (y,S-y))))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    symmetries()
    construction()
    rigidity_65()
    slide()
    eight()
    print(f"PASS Göbel construction, both motions and all {rules.count} real implications")
