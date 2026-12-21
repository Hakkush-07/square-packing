"""Exact universal rules for the two meshes and the finite board replay.

Whole-period counts, cell indices and translations are unbounded integers.
The remaining variables are real. These are the algebraic parts of
Patches.FiniteChecks, CoarseChecks and FineChecks, including wall.cpp.
"""
from pathlib import Path
import sys

from z3 import Abs, And, If, Ints, Not, Or, Q, Reals, SolverFor, sat, unsat

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "six-deletions"))
import rules
from rules import H, blend, high, inside, low, prove


def integers(name, domain, conclusion):
    s = SolverFor("QF_LIA")
    s.set(timeout=15000)
    s.add(*domain)
    if s.check() != sat:
        raise ArithmeticError(f"empty domain or unknown for {name}")
    s.add(Not(conclusion))
    if s.check() != unsat:
        raise ArithmeticError(name)
    rules.count += 1


def templates():
    # Instantiate every distinct block in Layout, and expand the compressed
    # local rectangles back to cells. Period multiplicity is handled by
    # layout() and Layout.total, never by a finite range of test boards.
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from periodic import DATA, D, FIELDS, grid
    for K, (n, last, bonus, _, _) in FIELDS.items():
        rows = [list(map(int, line.split())) for line in
                (DATA / f"field{K}.txt").read_text().splitlines()]
        C, W = rows[:n], rows[n:]
        R = n+3*K//2
        cost = {8: 16779288529296, 16: 130770025879861}[K]
        assert sum(map(sum,C)) == cost
        assert sum(map(sum,W)) == n*K*D
        assert (n, last, R, bonus) == {8:(42,41,54,7000000),16:(116,113,140,5600000)}[K]
        assert all(row == row[::-1] for row in W)
        assert all(z >= D for row in W[last:] for z in row)
        assert C == [list(col) for col in zip(*C)]
        for add in (0, bonus):
            width = R if add else 3*K
            cells = [[0]*width for _ in range(R)]
            for rect, mass in grid(C,W,K,add):
                assert all((t*K).denominator == 1 for t in rect)
                x,y,X,Y = (int(t*K) for t in rect)
                assert 0 <= x < X <= R and 0 <= y < Y <= width
                rho = mass*K*K*D/((X-x)*(Y-y))
                assert rho.denominator == 1 and rho > 0
                for i in range(x,X):
                    for j in range(y,Y):
                        cells[i][j] += int(rho)
            for i,row in enumerate(cells):
                for j,actual in enumerate(row):
                    if not add:
                        expected = W[i][j%K] if i < n else D
                    elif i < n and j < n:
                        expected = C[i][j]
                    elif i < n or j < n:
                        expected = W[min(i,j)][(max(i,j)-n)%K]
                    else:
                        expected = D
                    assert actual == expected+add


def layout(K, n, threshold):
    p,r,x,y,i,j,m,k = Ints("p r x y i j m k")
    X, Y = 2*n+K*p, 2*n+K*r
    R = n+3*K//2
    dom = [p >= 2, r >= 2, inside(x,0,X-1), inside(y,0,Y-1)]
    u, v = low(x,X-1-x), low(y,Y-1-y)
    integers("side lengths", [k >= threshold,p == k-threshold+2],
             And(p >= 2,2*X == K*(2*k+1)))
    integers("disjoint base strips", dom, And(
        (u < n) == Or(x < n,X-1-x < n), Or(x >= n,X-1-x >= n),
        (v < n) == Or(y < n,Y-1-y < n), Or(y >= n,Y-1-y >= n)))
    # The four sign choices yield exactly the four base corners,
    # the two strips in each direction, and the single central patch.
    integers("central patch", dom+[u >= n,v >= n], And(
        inside(x-n,0,K*p-1),inside(y-n,0,K*r-1)))
    integers("period address", dom+[v >= n], And(
        inside((y-n)/K,0,r-1), inside((y-n)%K,0,K-1),
        n+K*((y-n)/K)+(y-n)%K == y,
        (Y-1-y-n)%K == K-1-(y-n)%K))
    integers("unique strip index", [inside(j,0,K-1),y == n+K*i+j],
             And((y-n)/K == i, (y-n)%K == j))
    integers("translated wall", dom+[v >= n, y == n+K*m+i, inside(i,0,3*K-1)],
             And(i%K == (y-n)%K, (3*K-1-i)%K == K-1-(y-n)%K))
    integers("corner unfolding", dom+[x < R, y < R], And(
        Or(And(x < n,u == x),And(x >= n,u >= n)),
        Or(And(y < n,v == y),And(y >= n,v >= n))))
    integers("one wall",dom+[x < R,v >= n],And(
        Or(And(x < n,u == x),And(x >= n,u >= n)), y >= n, Y-1-y >= n))
    def hit(t):
        return If(t < R,1,0)
    a,b,c,d = hit(x),hit(X-1-x),hit(y),hit(Y-1-y)
    integers("supplements with multiplicity", dom, And(R < X, R < Y,
        (a+b)*(c+d) == a*c+a*d+b*c+b*d,
        (a+b)*(c+d) >= a*c, (a+b)*(c+d) <= 4))
    integers("outside board", [p >= 2,Or(i < 0,i >= X)], And(
        Not(inside(i,0,R-1)),Not(inside(X-1-i,0,R-1)),Not(inside(i-n,0,p*K-1))))
    # floor indices at points off the rational mesh
    a,b,c,x,z,q,t = Reals("a b c x z q t")
    prove("open cell from the other end", [a < K*x, K*x < a+1],
          And(b-1-a < K*(b/K-x), K*(b/K-x) < b-a))
    prove("period and reflection", [inside(x,1,2),Abs(x-z) < Q(709,1000)],
          And(inside(z,0,3),inside(3-z,0,3)))
    prove("phase translation", [q <= x, x < q+1], inside(x-q+1,1,2))
    prove("cost of all blocks", [b == 2*a+x,c == 2*a+z],
          4*q+2*(x+z)*a+x*z+4*(a+Q(3,2))**2*t == b*c-4*(a*a-q-(a+Q(3,2))**2*t))


def angles():
    u,v,x,y,a,b,c,s,d,t,f,g,h,r,L,S,k = Reals("u v x y a b c s d t f g h r L S k")
    def half(t):
        return And(t >= 0,(1+t)**2 <= 2)
    def span(t):
        return (1+2*t-t*t)/(2*(1+t*t))
    prove("half-angle inverse", [c*c+s*s == 1,0 <= s,s <= c,t*(1+c) == s],
          And(half(t), (1+t*t)*s == 2*t, (1+t*t)*c == 1-t*t))
    prove("span and cap", [half(t),half(u),u <= t], And(
        H <= span(u), span(u) <= span(t), span(t) <= Q(708,1000)))
    prove("finite frame", [x >= span(t),x <= L-span(t)],
          inside(low(x+(S-L)/2,S-x-(S-L)/2),(S-L)/2+span(t),S/2))
    prove("initial bins", [half(t)], inside(t,0,Q(167,400)))
    prove("children", [Abs(t-a) <= b,b >= 0], Or(
        Abs(t-(a-2*b/3)) <= b/3,Abs(t-a) <= b/3,Abs(t-(a+2*b/3)) <= b/3))
    prove("retained child", [half(t),a <= t], Or(a < 0,(1+a)**2 <= 2))
    # The test in angle_tree uses a strict cutoff. Check that an exact
    # endpoint tie is impossible for every denominator in the tree.
    from math import isqrt
    for depth in range(9):
        denom = 400*3**depth
        assert isqrt(2*denom**2)**2 < 2*denom**2
    prove("change of basis", [], 2*t*(1-u*u)-2*u*(1-t*t) == 2*(t-u)*(1+t*u))
    prove("half-angle error", [t >= 0,u >= 0,2*Abs(t-u) <= d],
          2*Abs(t-u)*(1+t*u) <= d*(1+t*t)*(1+u*u))
    prove("octagon", [d >= 0], (Abs(x)+d*Abs(y) <= H) ==
          And(Abs(x+d*y) <= H,Abs(x-d*y) <= H))
    prove("octagon rotates into square", [Abs(c) <= 1,Abs(s) <= d,
          Abs(x)+d*Abs(y) <= H,Abs(y)+d*Abs(x) <= H],
          And(Abs(c*x+s*y) <= H,Abs(c*y-s*x) <= H))
    prove("rotation addition", [], a*(c*x+s*y)+b*(c*y-s*x) ==
          (a*c-b*s)*x+(a*s+b*c)*y)
    # Convex clipping and the barycenter inclusion for Brunn–Minkowski
    prove("mixed half-plane", [f >= 0,g >= 0,h >= 0,f+g+h == 1,x <= r,y <= r,k <= r],
          f*x+g*y+h*k <= r)
    prove("translated linear form", [],
          a*(f*x+g*y-f*u-g*v) == f*a*(x-u)+g*a*(y-v))
    prove("diagonals", [inside(x,0,1),inside(y,0,1)],
          And(Or(x <= y,y <= x),Or(x+y <= 1,x+y >= 1)))
    prove("hull triangle double area", [],
          (x-a)*(v-b)-(u-a)*(y-b) == a*y-b*x+x*v-y*u+u*b-v*a)
    prove("inward mass", [inside(x,0,y),inside(a,0,b),d >= 0,d*d <= x*a],d*d <= y*b)
    prove("matrix support", [], (a*x+b*y+c*s)**2 >=
          2*(a*x+b*y+c*s)*(a*u+b*v+c*t)-(a*u+b*v+c*t)**2)
    prove("integer support", [k > 0,inside(d,0,k),0 <= x,0 <= y,0 <= s,
          2*k*low(x,low(y,s))-r >= h*k*k],
          And(2*k*x-r >= h*k*k,2*k*y-r >= h*k*k,2*k*s-r >= h*k*k))

def low_wall():
    q,Qm,s,S,c,d,h,t,u,x,X,y,e,z,Z,l,r,m,b,v,w,k = Reals(
        "q Q s S c d h t u x X y e z Z l r m b v w k")
    # The actual verifier rounds the upper endpoint up to a multiple
    # of 2^-24. All inequalities below hold up to the larger 1/99.
    assert 99*((2**24 + 99)//100) <= 2**24
    base = [inside(q,0,Q(1,99)), s*(1+q*q) == 2*q, d == s*q, c == 1-d]
    prove("low wall geometry", base+[h >= Q(1,16)], And(
          inside(s,0,Q(1,40)),s+d < h,c > 0,c*c+s*s == 1,d <= s*s))
    prove("sine monotonicity", base+[inside(Qm,q,Q(1,99)),S*(1+Qm*Qm) == 2*Qm],
          And(s <= S,s-q <= S-Qm))
    # Inverting the edge pair (c,s),(-s,c), in coordinates from
    # the lowest vertex. The extra part of the middle chord may
    # be taken before the complete period, by periodicity.
    dom = [s >= 0,c > 0,s <= c,c*c+s*s == 1,d == 1-c]
    def tile(x,y):
        return And(inside(c*x+s*y,0,1),inside(c*y-s*x,0,1))
    prove("first cap",dom+[inside(t,0,1),inside(x,0,c*t)],tile(x,s*t))
    prove("last cap",dom+[inside(t,0,1),inside(x,c*t,c)],tile(x-s,c+s*t))
    prove("middle chord",dom+[inside(u,s,c),inside(c*x,-s*u,1-s*u)],tile(x,u))
    prove("middle extra",dom+[inside(u,s,c),inside(c*x,-s*u,d-s*u),s*s >= d],
          inside(x,-s,0))
    prove("middle surplus",base+[q > 0],And(s > 0,d >= s*c*q))
    prove("period split", [inside(x,0,1)], (1-x)+x == 1)
    prove("cap losses",dom+[inside(t,0,1)], And(t-c*t == d*t, 1-c == d, c*t <= t))
    prove("cap integral loss", [m >= 0,k >= 0,d >= 0],
          ((0+d*m)/2 + (d*k+d*k)/2) == d*(m+2*k)/2)
    # Crossing height b=ih-s*l, relative to the indicated boundary.
    crossing = base+[q > 0, inside(l,-q,1), h >= Q(1,16)]
    prove("height domains",crossing+[inside(t,0,1)],
          And(inside(s*(t-l),-h,h),inside(s*(t-l-q),-h,h),
              s*(t-l)+c-1 == s*(t-l-q),inside(l+q,0,1+q)))
    prove("middle row lengths",crossing,And(inside(s*(1-l),0,s+d),
          inside(s*(l+q),0,s+d),h-s-d > 0))
    prove("root coverage",crossing+[inside(x,1,2),e == x+l],
          And(inside(e,1-Q(1,99),3),inside(e-s+q,x-s,x-s+1+q)))
    prove("pruning", [inside(x,X,y),inside(e,z,Z),inside(e,x-Qm,x+1)],
          And(z <= y+1,Z >= X-Qm,Or(e > x,z <= y)))
    # At relative phase u the ideal lower cap begins at t=u, while
    # the baseline begins at l. At the upper end it stops at u and
    # the baseline stops at l+q. This includes both overhang cases.
    def J(a):
        return high(a-u,0)*r-high(u-a,0)*m
    def primitive(t,a):
        return low(t-a,0)*r+high(t-a,0)*m
    prove("lower cap change", [inside(u,0,1),inside(l,-1,1)],
          primitive(1,l)-primitive(u,l)-(1-l)*m == J(l))
    prove("upper cap change", [inside(u,0,1),inside(l,0,2)],
          primitive(u,l)-primitive(0,l)-l*r == -J(l))
    prove("translated phase", [e == x+l], And(e-(x+u) == l-u,
          e-s+q-(x-s+u) == l+q-u))
    prove("J integrand order", [r >= 0,m >= 0,x <= y], J(x) <= J(y))
    prove("J moving interval", [x <= y,r >= 0,m >= 0],
          And(J(e-1) <= J(e),J(e-1) == high(e-(u+1),0)*r-high(u+1-e,0)*m))
    # Exact primitive on one constant cell and its clipped partial ends.
    prove("row moments", [], (y-x)*(2*e-x-y) == (2*e*y-y*y)-(2*e*x-x*x))
    prove("clipped J", [inside(u,x,x+1), t == high(x,low(x+1,e))],
          And(Or(u >= t,u <= e),Or(u <= t,u >= e)))
    # Between crossings, normals hit only the two end rows. The
    # intermediate row lengths and cap masses stay fixed. Include
    # both endpoints and the last row of background density one.
    prove("crossings and gaps",base+[h >= Q(1,16),inside(b,0,h)],
          Or(inside(b,-s,d),inside(b,d,h-s),inside(b,h-s,h+d)))
    prove("crossing coordinate", [s > 0,d == s*q,inside(b,-s,d)],
          And(inside(-b/s,-q,1),Or(b < 0,-b/s <= 0)))
    prove("within one row",base+[h >= Q(1,16),inside(b,d,h-s),inside(t,0,1)],
          And(inside(b+s*t,0,h),inside(b-d+s*t,0,h)))
    prove("gap endpoints",base,And(d == -s*(-q),h-s == h-s*1))
    prove("affine gap", [inside(t,0,1),b == blend(t,x,y)],
          (h-b-s)*r+(b-d)*m+k ==
          blend(t,(h-x-s)*r+(x-d)*m+k,(h-y-s)*r+(y-d)*m+k))
    prove("upright interpolation", [inside(b,0,h),h > 0],
          (h-b)*r+b*m+k == blend(b/h,h*r+k,h*m+k))
    prove("numerator enclosure", [inside(s,0,S),inside(q,0,Qm),m >= 0,
          S > 0,s > 0,r >= 0], And(s*q*m <= S*Qm*m,r/S <= r/s))
    prove("upper negative moment", [s <= S,k <= s-q,x <= X,e <= Z],
          And(x-S <= X-s,e-s+q <= Z-k))
    prove("first and last row lower sum", [inside(s,0,S),inside(q,0,Qm),
          h-S-S*Qm >= 0,inside(m,0,r),inside(k,0,q)],
          k*(h-S-S*Qm)*m <= q*(h-s-s*q)*r)
    prove("surplus in integer units", [h > 0,m > 0,s > 0],
          (x/(m*h*h))/(s/h) * (2*m*h*h) == 2*x*h/s)


def slices():
    # The exact chord of a rectangle clipped by a square is a minimum
    # of upper affine cuts minus a maximum of lower cuts. Split between
    # all pairwise intersections. Constant horizontal inequalities
    # give a height interval. These are the Strip.fits witnesses.
    x,y,r,s,a,b,t,d,k,l,m,n = Reals("x y r s a b t d k l m n")
    prove("line crossing", [a != b], (a*x+k == b*x+l) == (x == (l-k)/(a-b)))
    prove("no interior crossing", [a == b], (a*x+k <= b*x+l) == (a*y+k <= b*y+l))
    prove("strip affine choices", [inside(t,0,1),a*x+k <= b*x+l,a*y+k <= b*y+l],
          a*blend(t,x,y)+k <= b*blend(t,x,y)+l)
    prove("interval cut", [a != 0], (a*x+b*y <= d) ==
          If(a > 0,x <= (d-b*y)/a,(d-b*y)/a <= x))
    prove("trapezoid integral", [], (y-x)*(a*x+b+a*y+b) == a*(y*y-x*x)+2*b*(y-x))
    prove("piece additivity", [], (y-x)*(a*x+b+a*y+b) ==
          (t-x)*(a*x+b+a*t+b)+(y-t)*(a*t+b+a*y+b))
    prove("constant density row", [m >= 0,inside(r,0,m),inside(s,0,m),x <= y],
          (y-x)*(r+s)/2 <= (y-x)*m)
    prove("affine length under scale", [s > 0],
          ((b+s*y)-(b+s*x))*(r+d)/2 == s*(y-x)*(r+d)/2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    templates()
    layout(8,42,12)
    layout(16,116,16)
    for group in (rules.symmetry, rules.subdivisions, rules.mixtures, angles, slices, low_wall):
        group()
    print(f"PASS {rules.count} integer and real inequalities for finite boards and periodic fields")
