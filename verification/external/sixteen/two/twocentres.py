from collections import Counter
from functools import lru_cache
from itertools import combinations
import subprocess
import sys

from enum3 import F, G, J, M, V, X, around, mean, opts, vtx
import points

p0 = None

@lru_cache(None)
def run(inc,A):
 print(30,len(A),*[v for p in inc+A for v in p],file=p0.stdin,flush=True)
 return tuple(map(int,p0.stdout.readline().split()))
def approx(c,i,kind,add=()):
 S,A,U,P,D,j=c
 if i==-1:
    e,f,v = next((e,f,v)for e,f,v in G if f[j]==1)
    inc=tuple(M[e[r]]for r in sorted(X))
 else:
    i,j0,k=P[i]
    e,f,v=min(((e,f,v)for e,f,v in G if f[j0]==1 or f[k]==1),key=lambda g:(g[0][i],max(g[1][j0],g[1][k])))
    if f[k]==1:j0,k=k,j0
    inc=(M[e[i]],F[f[k]])
 av=sorted(set(M+F)-set(inc+(F[1],)))
 if kind==0:return inc,tuple(av)
 if i!=-1:
    other=[M[e[7]],M[e[10]]]
    if j>=0:other.append(F[f[j]])
    for l,r in combinations(other,2):av.append(mean([l,r]))
 for ix,jx,kx in P:
    if ix==i:continue
    for a,b in combinations([M[e[ix]],F[f[jx]],F[f[kx]]],2):av.append(mean([a,b]))
 for ix,jx in U: av.append(mean([M[e[ix]],F[f[jx]]]))
 for x in V-set(S):
    pt=vtx(v[x]);av.append(pt)
    for r in range(3):av.append(tuple(b*6//5 if l!=r else b for l,b in enumerate(pt)))
 q=[]
 for ix,x in D:
    z=M[e[ix]]
    p=vtx(v[x])
    for r in range(3):q.append(tuple(b*6//5 if l!=r else b for l,b in enumerate(p)))
    q.append(tuple(b if b else p[l]*2//5 for l,b in enumerate(z)))
    for r in range(3):
     if z[r]:
       q.append(tuple(b if b and l!=r else (b*6//5 if b else p[l]*2//5)for l,b in enumerate(z)))
       q.append(tuple(b if l!=r else b*66//50 for l,b in enumerate(z)))
 for ix in A:
    z=M[e[ix]]
    for r in range(3):
        if z[r]:
           q.append(tuple(b if l!=r else b*68//50 for l,b in enumerate(z)))
           for off in [-200,200]:
             q.append(tuple(b if b and l!=r else (b*6//5 if b else off)for l,b in enumerate(z)))
    for off in [-200,200]:q.append(tuple(b or off for b in z))
 dist=lambda p:sum(sum((x-y)**2 for x,y in zip(p,v))for v in inc+(F[1],))
 if kind==2:av,q=av[:15],av[15:]+q
 av+=sorted(q,key=dist)
 return inc,tuple(av[:64])
def ck(c):
 S,A,U,P,D,j=c
 b= (j>=0)
 if (len(S)-3)+sum(1 for i,x,y in P if x^1==y)>1:return "op"
 L=list(range(len(P)))+([-1]if b else [])
 for kind in [0,1,2]:
    for i in L:
        if run(*points.initial(c,i,approx(c,i,kind)))[0]:return ('double'if i==-1 else 'pair')+str(kind)
 return "ok"

def trans(f):
    def shift(q):return tuple(sum(q[r]*b[p]//500 for r,b in enumerate([F[f[1]],F[f[3]],F[f[5]]]))for p in range(3))
    return shift

def explore(n,extra=()):
 key,c=common[n]
 S,A,U,P,D,j=c;a=key[0]
 i,j,k=P[0]
 e,f,v=min(((e,f,v)for e,f,v in G if f[j]==1 or f[k]==1),key=lambda g:(g[0][i],max(g[1][j],g[1][k])))
 inc,avoid=approx(c,0,2)
 shift=trans(f)
 add=list(extra)
 if a:
    Q = [(0,0,0)]+[F[z]for z in J-{j,k,1}]
    add.extend(Q);add.extend(mean([w,q]) for w,q in combinations(Q,2))
    add.append(mean(Q))
    add.extend(mean([w,q])for w,q in combinations([F[1],M[7],M[10]],2))

 av=tuple(dict.fromkeys(tuple(map(shift,add))+avoid))
 return inc,av[:64]

def canonp(c):
 S,A,U,P,D,j=c
 i,r,s=P[0]
 if i not in around[r]:r,s=s,r
 e,f,v = next((e,f,v) for e,f,v in G if f[r]==1 and e[i]==10)
 return tuple(sorted(v[x] for x in S)), tuple(sorted(e[t] for t in A)),tuple(sorted((e[t],f[y])for t,y in U)),((10,1,f[s]),),tuple(sorted((e[t],v[y])for t,y in D)),f[j], tuple(sorted(e[t]for t in X))

def reduced(n,variant=0):
 key,c=common[n]
 S,A,U,P,D,j,L=canonp(c)
 assert P[0][-1]==5
 inc=(M[10],F[5])
 needed=set(M+F)-set(inc+(F[1],))
 ext=[]
 for i in A:
    ext.extend(tuple(k or t for k in M[i])for t in [-200,200])
    for r in range(3):
      if M[i][r]!=0:
        ext.extend(tuple((b*6//5 if p==r else b)if b else t for p,b in enumerate(M[i]))for t in [-200,200])
        ext.append(tuple((b*68//50 if p==r else b)for p,b in enumerate(M[i])))
 for ix,x in D:
    z=M[ix];p=vtx(x)
    for r in range(3):ext.append(tuple(b*6//5 if l!=r else b for l,b in enumerate(p)))
    ext.append(tuple(b if b else p[l]*2//5 for l,b in enumerate(z)))
    for r in range(3):
     if z[r]:
       ext.append(tuple(b if b and l!=r else (b*6//5 if b else p[l]*2//5)for l,b in enumerate(z)))
       ext.append(tuple(b if l!=r else b*66//50 for l,b in enumerate(z)))
 for x in V-set(S):
    sx=vtx(x)
    ext.extend(tuple(v if i==r else v*6//5 for i,v in enumerate(sx))for r in range(3))
    ext.append(sx)
    for r in range(3):ext.append(tuple(v if i!=r else v*775//500 for i,v in enumerate(sx)))
 for i,x in U:
    ext.append(mean([F[x],M[i]]))
 dd=[M[i]for i in L]+[F[j]]
 ext.extend(mean(v)for v in combinations(dd,2))
 if key[0]:
    C=[(0,0,0),F[0],F[2],F[4]]
    ext.extend(mean(v)for v in combinations(C,2))
    ext.append((0,0,0))
 dist=lambda v:sum(sum((a-b)**2 for a,b in zip(v,u))for u in inc+(F[1],))
 ext=sorted(set(ext)-needed,key=lambda v:(dist(v),v))
 if variant==1:ext=[v for v in ext if v[0]>=0 and v[2]>=0]
 if variant==2:ext=[v for v in ext if v[0]>=0 and v[2]>=0 and sum(map(abs,v))<=1550]
 if variant==3:ext=[v for v in ext if v[0]>=0 and v[2]>=0 and sum(map(abs,v))<=1200]
 av=tuple(sorted(needed)+ext)[:64]
 return inc,av

def central(n):
 key,c=common[n]
 S,A,U,P,D,j=c
 i,j,k=P[0]
 taken={j,k,1}
 fac=J-taken
 e,f,v=next((e,f,v)for e,f,v in G if f[min(fac)]==1)
 shift=trans(f);inc=tuple(F[f[t]]for t in sorted(fac)[1:])+((0,0,0),)
 av=set(M+[F[f[t]]for t in taken])
 for u in ([F[f[1]],M[e[7]],M[e[10]]],[M[e[i]],F[f[j]],F[f[k]]]):
    av.update(mean([x,y]) for x,y in combinations(u,2))
 for ix in A:
    z=M[e[ix]]
    for off in [-200,200]:
       av.add(tuple(b or off for b in z))
       for r in range(3):
        if z[r]:av.add(tuple(b if b and l!=r else (b*6//5 if b else off)for l,b in enumerate(z)))
    for off in [-50,50,-125,125]:av.add(tuple(b or off for b in z))
 return inc,tuple(sorted(av,key=lambda p:sum(x*x for x in p))[:64])


def require(cond):
 if not cond:raise RuntimeError("An exclusion could not be reproduced")
def switch(path):
 global p0
 if p0 is not None:
    p0.stdin.close()
    require(p0.wait()==0)
 run.cache_clear()
 p0=subprocess.Popen([path],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
common=[]
if __name__=="__main__":
 switch(sys.argv[1] if len(sys.argv)>1 else './pairtest')
 for key,L in opts():
  if not key[1] or not key[2]:continue
  rows=[c for c in L if c[-1]==1]
  summary=Counter()
  for c in rows:
     r=ck(c)
     summary[r]+=1
     if r=='ok':common.append((key,c))
  print("Initial",key,len(rows),dict(summary),flush=True)
 require(len(common)==32)
 with open("rows.txt") as fp:
     require(fp.read().splitlines()==[f"{idx} {key} {c}" for idx,(key,c) in enumerate(common)])
 for n,(key,c) in enumerate(common):print(n,key,c,flush=True)
 def verify(row,fn):
  for i in row:
     ret=run(*points.later(i,fn.__name__,fn(i)))
     print(fn.__name__,i,ret,flush=True)
     require(ret[0])
 verify([20,23,26,28,31],explore)
 switch(sys.argv[2])
 verify([6,19,21,24,25,27,29],reduced)
 switch(sys.argv[3])
 verify([22,30],central)
 p0.stdin.close()
 require(p0.wait()==0)
 print('PASS')
