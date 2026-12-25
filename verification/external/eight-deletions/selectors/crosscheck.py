"""Optional exact rational tests against the projection definition.
The continuous proof uses verify.cpp, independently of this test.
"""
from fractions import Fraction as Q
from itertools import product, accumulate
from functools import lru_cache
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import sys
import os
import subprocess as sp

source = Path(__file__).resolve().parent
assert sys.argv[1:] in (["17"], ["18"])
here = source / sys.argv[1]
E, D = 2**26, 2**27
G = 20 * E
rays = [(1,0),(8,1),(1,1),(1,8),(0,1),(-1,8),(-1,1),(-8,1),(-1,0)]
def det(x,y):
    return x[0]*y[1]-x[1]*y[0]

def at(n,w):
    if n[1] < 0:
        return -at((-n[0],-n[1]), w)
    for i,(a,b) in enumerate(zip(rays,rays[1:])):
        if det(a,n)>=0 and det(n,b)>=0:
            return Q(det(n,b)*w[i] + det(a,n)*w[i+1], det(a,b))
    raise RuntimeError(n)

with open(here/'cover.txt') as f:
    k,n,T = map(int,next(f).split())
    rows=[]
    for _ in range(n):
        h,a,b,f1,g,c,d,*weights=map(int,next(f).split())
        shifts=(0,a+7*f1,a,a+7*g,0,b+7*d,b,b+7*c,0)
        rows.append((h,shifts,weights,[0]+list(accumulate(weights))))

@lru_cache(maxsize=12000)
def tests(w,p,q,r):
    ns=rays[:-1]+[(q,p),(-p,q)]
    out=[]
    for i,n in enumerate(ns):
        u,v=n
        rad=G*(abs(q*u+p*v)+abs(q*v-p*u))
        s=at(n,w) if i>=8 else w[i]
        assert int(s)==s
        out.append((2*r*u,2*r*v,rad,2*r*int(s)))
    return out

def integral(X,weights,pre):
    i=int(X//E)
    return pre[i]*E+(X-i*E)*weights[i] if i<len(weights) else pre[-1]*E

def direct(x,y,p,q,r):
    # Pull the tile back through each of the eight board symmetries.
    total=Q(0)
    for swap,fx,fy in product(range(2),repeat=3):
        X,Y=(y,x) if swap else (x,y)
        if fx: X=k*G-X
        if fy: Y=k*G-Y
        if 2*r*(max(X,Y)-k*G//2)>G*(q+p):
            continue
        ps=-p if (swap+fx+fy)%2 else p
        for h,w,weights,pre in rows:
            if 2*r*abs(Y-h)>G*(q+p):
                continue
            left,right=0,k*G//2
            for u,v,rad,shift in tests(w,ps,q,r):
                # |u*(Xanchor-X) + v*(h-Y) + shift| <= rad
                a=u*X-v*(h-Y)-shift
                if u<0: u,a=-u,-a
                if u:
                    left=max(left,Q(a-rad,u))
                    right=min(right,Q(a+rad,u))
                elif abs(a)>rad:
                    right=left
                if right<=left:
                    break
            if right>left:
                total+=integral(right,weights,pre)-integral(left,weights,pre)
    return total

def examples():
    rng=Random(316281)
    with open(here/'credits.txt') as f:
        next(f)
        centers=[((20+i)*(E//2),(20+j)*(E//2)) for i,j,_ in (map(int,s.split()) for s in f)]
    for a,b in [(1,65536),(1,101),(1,31),(1,17),(1,16),(1,13),(1,7),(1,4),(1,3),(2,5),(12,29),(408,985)]:
        p,q,r=2*a*b,b*b-a*a,b*b+a*a
        assert 0<p<q and p*p+q*q==r*r
        lo=G*(q+p)//(2*r)+1
        hi=k*G//2
        pts=[(lo,lo),(lo,hi),(hi,lo),(hi,hi),(hi-E,lo+E),(lo+1,hi-2*E)]
        pts+=centers
        pts += [(rng.randint(lo,hi),rng.randint(lo,hi)) for _ in range(8)]
        pts += [(rng.randint(lo,hi),rng.randint(hi-G,hi)) for _ in range(4)]
        for x,y in pts:
            if min(x,y)>=lo:
                yield x,y,p,q,r

def main():
    samples=list(examples())
    inp=''.join(f'{x} {y} {D*p//q} {D*p//q+1}\n' for x,y,p,q,r in samples)
    with TemporaryDirectory() as d:
        exe=Path(d)/'probe'
        sp.run([os.environ.get("CXX","c++"),'-std=c++17','-O2','-pthread','probe.cpp','-o',str(exe)],cwd=source,check=True)
        proc=sp.run([str(exe)],input=inp,cwd=here,check=True,text=True,capture_output=True)
    results=list(map(int,proc.stdout.split()))
    assert len(results)==len(samples)
    errors=[]
    for case,charge in zip(samples,results):
        exact=direct(*case)
        assert 0<charge<=exact,(case, charge, exact)
        errors.append((exact-charge)/(E*T))
    print('PASS exact projection comparisons',len(errors),'max slack',float(max(errors)))

if __name__=='__main__':
    main()
