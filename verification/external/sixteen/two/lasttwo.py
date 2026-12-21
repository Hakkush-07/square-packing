"""Exclusions for rows 4 and 16, using the point obtained in reach.py."""
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
axes=(1,2,4)
V=set(range(8))
edges=[(x,x+d)for x in range(8)for d in axes if not x&d]
I=set(range(12))
J=set(range(6))
face=[{x for x in V if x&d==t}for d in axes for t in (0,d)]
around=[{i for i in I if set(edges[i])<=f}for f in face]
star=[{i for i in I if x in edges[i]}for x in V]
opp={(i,j):next(k for k in around[j] if not set(edges[k])&set(edges[i]))for j in J for i in around[j]}
def vtx(v):return tuple(500 if v&d else -500 for d in axes)
def mean(X):return tuple(sum(t)//len(t) for t in zip(*X))
M=[mean(list(map(vtx,e)))for e in edges]
F=[mean(list(map(vtx,f)))for f in face]
import subprocess,sys
if __name__ == "__main__":
    p0=subprocess.Popen([sys.argv[1] if len(sys.argv)>1 else './pairtest'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
@lru_cache(None)
def run(inc,A):
 print(30,len(A),*[v for p in inc+A for v in p],file=p0.stdin,flush=True)
 return tuple(map(int,p0.stdout.readline().split()))

def require(cond):
 if not cond:raise RuntimeError("An exclusion could not be reproduced")
def switch(path):
 global p0
 p0.stdin.close()
 require(p0.wait()==0)
 run.cache_clear()
 p0=subprocess.Popen([path],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)

def shift(p):return (-p[1],-p[2],p[0])
def canon(i):return tuple(map(shift,i))
def rect(i):
 z=M[i];q=[]
 for r in range(3):
    if z[r]:
       q.append(tuple(b if l!=r else b*68//50 for l,b in enumerate(z)))
       for off in [-200,200]:
          q.append(tuple(b if b and l!=r else (b*6//5 if b else off)for l,b in enumerate(z)))
 for off in [-200,200]:q.append(tuple(b or off for b in z))
 return q
def qprobe(mix):
 inc=(M[0],(500,-600,-600)if mix else (-500,-600,-200))
 av=list(set(M+F)-set([M[0],F[2]]))
 av.extend([(x,-520,0)for x in (100,200)])
 if not mix:av.append((500,-600,-600))
 av.extend([(600,-500,-600),(600,-600,-500), (-500,-600,-600)])
 for v in [0,3,5]:
    p=vtx(v)
    av.append(p)
    for i in range(3):av.append(tuple(b if l==i else b*6//5 for l,b in enumerate(p)))
 av.extend(rect(3)+rect(4))
 av.extend([(0,-500,500),(0,-600,500),(0,-660,500),(0,-500,660),(-200,-500,600),(-200,-600,500),(-200,-500,500)])
 return canon(inc),canon(list(dict.fromkeys(av))[:64])

def qp(x):
 inc=(M[10],F[5]);needed=set(M+F)-set(inc+(F[1],))
 extra=[]
 for ix in [3,4,6,9,11]:extra.extend(rect(ix))
 for ix in [0,2,3,5,7]:
    pt=vtx(ix)
    extra.append(pt)
    for r in range(3):
      extra.append(tuple(b if r==l else b*6//5 for l,b in enumerate(pt)))
      extra.append(tuple(b*775//500 if l==r else b for l,b in enumerate(pt)))
 for u in [(M[5],F[3]),(M[7],F[3]),(M[5],M[7]),(M[0],F[2]),(M[1],F[4]),(M[2],F[0])]:extra.append(mean(u))
 extra+= [(0,-500,660),(0,-600,500),(0,-500,600),(-200,-500,600),(-200,-600,500),(-200,-500,500),(0,-660,500)]
 dist=lambda v:sum(sum((a-b)**2 for a,b in zip(v,u))for u in inc+(F[1],))
 rest=sorted(set(extra)-needed,key=lambda v:(dist(v),v))
 return inc,tuple([(0,520,250),(x,-520,0)]+sorted(needed)+rest)[:64]

if __name__ == "__main__":
    for x in [100,200]:
     ans=run(*qp(x))
     print("Point of P",x,ans,flush=True)
     require(ans[0])
    for b in [False,True]:
     if b:switch(sys.argv[2])
     ans=run(*qprobe(b))
     print("Neighbour",b,ans,flush=True)
     require(ans[0])
    p0.stdin.close()
    require(p0.wait()==0)
    print("PASS")
