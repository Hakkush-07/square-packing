"""Exact test of the candidate for cubes with an edge parallel to a wall normal.
Points, lengths and rotation tests use integers only.  Scaled length unit = 1000.
"""
from itertools import combinations
from math import comb
from inputs import read_inputs

points, _ = read_inputs()
def projections(axis):
    cuts=sorted({-1000,1000}|{q[axis]+s for q in points for s in (-500,500)
                                if abs(q[axis]+s)<1000})
    sets=set()
    for a,b in zip(cuts,cuts[1:]):
        sets.add(frozenset(q[:axis]+q[axis+1:] for q in points
                           if abs(2*q[axis]-a-b)<=1000))
    return sorted(tuple(sorted(q)) for q in sets if not any(r<q for r in sets))

def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mul(a,b):
    p=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):p[i+j]+=x*y
    return tuple(p)
def lin(a,x,b,y):return tuple(x*u+y*v for u,v in zip(a,b))
D=(1,0,1)
C=(1,0,-1)
S=(0,2,0)
T=lin(C,1,S,1)
wall=lin(D,1500,T,-500)
def initial(p):
    # Common factor 12*200^4, interval [0,83/200], degree four.
    return tuple(sum(p[j]*83**j*200**(4-j)*comb(i,j)*(12//comb(4,j))
                     for j in range(i+1)) for i in range(5))
def split(p):
    a,b=[],[]
    for j in range(5):
        a.append(p[0]<<(4-j));b.append(p[-1]<<(4-j))
        p=tuple(x+y for x,y in zip(p,p[1:]))
    return tuple(a),tuple(reversed(b))

def run(points):
    L=[]
    for x,y in points:
        for a in (lin(C,x,S,y),lin(C,y,S,-x)):
            for s in (1,-1):L.append(lin(a,s,D,500))
    # A label requires a signed component of the intrinsic centre to exceed L/D.
    # Each conflict edge is valid where its polynomial is nonnegative.
    tests=[(i,i,initial(sub(mul(l,D),mul(T,wall)))) for i,l in enumerate(L)]
    for i,j in combinations(range(len(L)),2):
        if i//4==j//4:continue
        l,h=L[i],L[j]
        if i//2%2==j//2%2:
            if i%2==j%2:continue
            poly=mul(D,lin(l,1,h,1))
        else:
            if i//2%2:l,h=h,l
            # world coordinates are c*A-s*B and s*A+c*B
            if i%2==j%2:terms=lin(mul(S,l),1,mul(C,h),1)
            else:terms=lin(mul(C,l),1,mul(S,h),1)
            poly=sub(terms,mul(wall,D))
        tests.append((i,j,initial(poly)))

    def visit(gone,tests,level):
        gone=gone.copy()
        later=[]
        for i,j,p in tests:
            if min(p)>=0:
                gone[i]|=1<<j
                gone[j]|=1<<i
            elif max(p)>=0:later.append((i,j,p))
        groups=[15<<(4*i) for i in range(len(points))]
        dead=sum(1<<i for i,mask in enumerate(gone) if mask>>i&1)
        def possible(chosen,blocked):
            if len(chosen)==len(groups):return True
            opts=min((g & ~blocked for k,g in enumerate(groups) if k not in chosen),
                     key=lambda mask:bin(mask).count('1'))
            while opts:
                v=opts&-opts
                i=v.bit_length()-1
                if possible(chosen|{i//4},blocked|gone[i]):return True
                opts-=v
            return False
        if not possible(set(),dead):return 1,level
        if level>=24 or not later:raise RuntimeError(('unresolved angle range',level,points))
        left=[];right=[]
        for i,j,p in later:
            l,r=split(p)
            left.append((i,j,l));right.append((i,j,r))
        a,h=visit(gone,left,level+1)
        b,k=visit(gone,right,level+1)
        return a+b,max(h,k)
    return visit([0]*len(L),tests,0)

if __name__=='__main__':
    total=0
    for axis in range(3):
        for Q in projections(axis):
            for s in (1,-1):
                leaves,level=run([(x,s*y) for x,y in Q])
                print('xyz'[axis],len(Q),s,leaves,level,flush=True)
                total+=leaves
    print('All sections passed. Total angular leaves',total)
