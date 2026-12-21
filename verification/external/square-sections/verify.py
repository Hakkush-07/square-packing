"""Exact certificate for square-containing sections in a height-five slab.
Python 3.9+ standard library.  No floating point, solver, or external data.
See SquareSections.LocalChecks and arithmetic.py for the continuous reduction.
"""
from math import isqrt
from pathlib import Path

S, T = 10**8, 10**5
U = S // 100
N = S*S

def require(test, msg):
    if not test:
        raise ValueError(msg)

area, bonus = [0]*501, [0]*501
rows = Path(__file__).with_name('weights.txt').read_text().splitlines()
for line in rows:
    i, x, y = map(int, line.split())
    require(0 <= i <= 250 and x >= 0 and y >= 0, 'bad weights')
    for j in (i, 500-i):  # A midpoint row is added twice.
        area[j] += x
        bonus[j] += y
X, Y = sum(area), sum(bonus)
require((X, Y) == (410624, 59600), 'wrong totals')
print(f'Area {X}/{T}   square {Y}/{T}')
for m in (19,20,22,24):
    print(f'm = {m}   bound at side five = {25*X+m*Y}/{T}')

# Near-axis proof, bottom closest to j/100.  We discard both endpoint bonuses.
def phase(j):
    full = sum(area[i]+bonus[i] for i in range(j+1,j+100))
    edge = min(area[j],area[j+100]) if j else area[100]
    return 1000*full + 998*edge
v, j = min((phase(j),j) for j in range(201))
require(v >= 1000*T, 'phase failed')
print(f'Least phase {v}/{1000*T} at j = {j}')

# At integer arguments x, obtain P(x) = sum w(z-x)_+^2,
# Q(x) = sum w(z-x)_+, and the active weight by suffix moments.
moments = [(0,0,0)]*502
for i in reversed(range(501)):
    m0,m1,m2 = moments[i+1]
    z = i*U
    moments[i] = m0+area[i],m1+area[i]*z,m2+area[i]*z*z

def PQ(x):
    m0,m1,m2 = moments[min(501, x//U+1)]
    return m2 - 2*x*m1 + x*x*m0, m1 - x*m0, m0

def floor_ratio(p,q):
    require(q > 0, "nonpositive divisor")
    k = p//q
    require(k*q <= p < (k+1)*q, "floor direction")
    return k

def high(x,c):
    # Round D(x,c) upward. D here includes the factor two.
    p,q,_ = PQ(x)
    if c == 0:
        return 2*q
    return ceildiv(p-PQ(x+c)[0],c)

def support(x0,c0):
    # Supporting plane to D at (x0,c0), rounded down only on evaluation.
    p,q,m = PQ(x0)
    if c0 == 0:
        return lambda x,c: 2*q - m*(2*(x-x0)+c)
    p1,q1,_ = PQ(x0+c0)
    val = c0*(p-p1)
    dx = 2*c0*(q1-q)
    dc = 2*c0*q1-(p-p1)
    require(dx <= 0, "support must be nonincreasing in x")
    return lambda x,c: floor_ratio(val+dx*(x-x0)+dc*(c-c0),c0*c0)

def ceildiv(p,q):
    return -floor_ratio(-p,q)

def depth(a,A,b,B,c,C):
    # Upper bound on gamma dot L, in units 1/S. Lowercase is a
    # lower endpoint, uppercase an upper endpoint.  10*S disables the test.
    limit = 10*S
    if 10*a >= 9*S:
        limit = 2*(B+C)
    if 2*A*C*S <= b*(N-C*C):
        R = isqrt(N-C*C)
        limit = min(limit,ceildiv(2*(A*B*S+C*(N-c*c)),R*S))
    t,u = b+c,B+C
    if u*(N+2*C*C) <= 4*c*N and 2*A*A*u*u <= (2*N-u*u)*N:
        R = isqrt((2*N-u*u)//2)
        num = A*max(A*u,(B-c)*S)+B*max(N-b*t,A*S)+C*max(N-c*t,A*S)
        limit = min(limit,ceildiv(num,R*S))
    return limit

squares = [(i*U,y) for i,y in enumerate(bonus) if y]

def enough(b,B,c,C,h,H,G):
    # Concavity in each of b,c,h reduces the test to eight corners.
    r,s,g = (b+B)//2,(c+C)//2,(h+H)//2
    require(0 <= b <= B and 0 <= c <= C and B*B+C*C < N and
            0 <= h <= H and 0 <= G <= Y < T, "corner domain")
    u = isqrt(N-r*r-s*s)
    require(0 < u and u*u+r*r+s*s <= N, "tangent point")
    first = support(g,s)
    last = support(g+u+r,s)
    for v in (b,B):
        for w in (c,C):
            low_a = isqrt(N-v*v-w*w)
            high_a = ceildiv(N-r*v-s*w,u)
            require(low_a**2+v*v+w*w <= N and u*high_a >= N-r*v-s*w,
                    "rounded corner heights")
            prod = v*(N-s*w)-r*(2*r*v-r*r)   # upper bound for u*a*v
            for f in (h,H):
                val = (first(f,w) + last(f+high_a+v,w)
                       - high(f+low_a,w) - high(f+v,w))
                if S*u*val < 2*(T-G)*prod:
                    return False
    return True

def verify():
    nodes = empty = accepted = deepest = 0
    stack = [((S//1000,0,0),(71*U,58*U,2*S),0)]
    while stack:
        lo,hi,level = stack.pop()
        nodes += 1
        deepest = max(level,deepest)
        b,c,h = lo
        B,C,H = hi
        b,C = max(b,c),min(B,C)
        if b>B or c>C or 2*b*b+c*c>N:
            empty += 1
            continue
        a = max(b,isqrt(N-B*B-C*C))
        A = min(S,isqrt(N-b*b-c*c)+1)
        if a>A or 2*h+a+b+c>5*S:
            empty += 1
            continue
        d = depth(a,A,b,B,c,C)
        require(a >= b and A*A+b*b+c*c >= N and
                (a == b or a*a+B*B+C*C <= N), "orientation enclosure")
        G = sum(y for z,y in squares if 2*min(z-H,h+a+b+c-z)>=d)
        if enough(b,B,c,C,h,H,G):
            accepted += 1
            continue
        k = max(range(3),key=lambda i:hi[i]-lo[i])
        mid = (lo[k]+hi[k])//2
        require(mid>lo[k] and level<88, f'unresolved box {lo} {hi}')
        stack.append((lo[:k]+(mid,)+lo[k+1:],hi,level+1))
        stack.append((lo,hi[:k]+(mid,)+hi[k+1:],level+1))
    print(f'Boxes {nodes}   excluded {empty}   certified {accepted}   depth {deepest}')
    require(nodes == 2*(empty+accepted)-1, 'incomplete tree')
    print('PASS')

if __name__ == '__main__':
    verify()
