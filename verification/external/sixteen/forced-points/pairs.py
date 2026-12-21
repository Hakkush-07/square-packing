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
G=[]
for t in permutations(range(3)):
 for u in product([1,-1],repeat=3):
    def g(x):return tuple(x[i]*s for i,s in zip(t,u))
    G.append(([M.index(g(x))for x in M],[F.index(g(x))for x in F],[list(map(vtx,range(8))).index(g(vtx(x)))for x in range(8)]))
def canon(S,A,U,P,D):
 return min((tuple(sorted(c[x]for x in S)),tuple(sorted(e[i]for i in A)),tuple(sorted((e[i],f[j])for i,j in U.items())),tuple(sorted((e[i],*sorted(f[j]for j in P[i]))for i in P)),tuple(sorted((e[i],c[x])for i,x in D.items())))for e,f,c in G)
def cases(a,k,h):
 nf=6-3*a-2*k
 nw=6+3*a+k-h
 if nf<0:return
 for S0 in combinations(V,4+a):
    if S0!=min(tuple(sorted(c[x] for x in S0))for e,f,c in G):continue
    S=set(S0)
    for H in combinations(S,h):
      B=S-set(H)
      possible=set().union(*(star[x] for x in B))
      if len(possible)<nw:continue
      for d in product(*(star[x]for x in H)):
        if len(set(d))<h:continue
        D=dict(zip(d,H))
        for a0 in combinations(possible-D.keys(),nw):
          A=set(a0)
          if any(star[x]<=A and all(x^b not in S for b in axes)for x in B):continue
          W=A|set(d)
          charges=[len(face[j]-S)+len(around[j]&W)for j in J]
          if max(charges)>5 or min(charges)<4:continue
          fs={j for j in J if charges[j]==4}
          if len(fs)!=nf or any(opp[i,j]in A for j in fs for i in around[j]&A):continue
          for e in product(*(around[j]-W for j in fs)):
            if len(set(e))<nf:continue
            U=dict(zip(e,fs))
            rest=I-W-set(e)
            for z in permutations(J-fs,2*k):
                if any(q>r for q,r in zip(z[::2],z[1::2])):continue
                if a and any(j^1 in fs|set(z) for j in fs|set(z)):continue
                P={i:{j,l}for i,j,l in zip(rest,z[::2],z[1::2])}
                yield canon(S,A,U,P,D)
import subprocess,sys
if __name__ == '__main__':
    p0=subprocess.Popen([sys.argv[1] if len(sys.argv)>1 else './pairtest'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
@lru_cache(None)
def run(inc,A):
 print(30,len(A),*[v for p in inc+A for v in p],file=p0.stdin,flush=True)
 return tuple(map(int,p0.stdout.readline().split()))
def tup(t,i,kind):
 S,A,U,P,D=t
 i,j,k=P[i]
 if kind==0:
    e,f,v=min(((e,f,v)for e,f,v in G if f[j]==1 or f[k]==1),key=lambda g:(g[0][i],max(g[1][j],g[1][k])))
    if f[k]==1:j,k=k,j
 else:e,f,v=next((e,f,v)for e,f,v in G if f[j]==1)
 inc=(M[e[i]],F[f[k]])
 av=sorted(set(M+F)-set(inc+(F[1],)))
 if kind==0:return inc,tuple(av)
 for ix,jx,kx in P:
    if ix==i:continue
    for a,b in combinations([M[e[ix]],F[f[jx]],F[f[kx]]],2):av.append(mean([a,b]))
 for ix,jx in U: av.append(mean([M[e[ix]],F[f[jx]]]))
 for x in V-set(S):
    pt=vtx(v[x]);av.append(pt)
    for r in range(3):av.append(tuple(b*6//5 if l!=r else b for l,b in enumerate(pt)))
 q=[]
 for ix in A:
    z=M[e[ix]]
    for r in range(3):
        if z[r]:
           for off in [-200,200]:
             q.append(tuple(b if b and l!=r else (b*6//5 if b else off)for l,b in enumerate(z)))
    for off in [-200,200]:q.append(tuple(b or off for b in z))
 dist=lambda p:sum(sum((x-y)**2 for x,y in zip(p,v))for v in inc+(F[1],))
 if kind==2:av,q=av[:15],av[15:]+q
 av+=sorted(q,key=dist)
 return inc,tuple(av[:64])
def cross(c,verbose=False):
 S,A,U,P,D=c
 S=set(S);H={v for i,v in D};B=S-H
 R=set(A)
 mark=R|{i for i,j in U if not (set(edges[i])&S) and opp[i,j]in R and len(around[j]&R)>=2}
 for j in J:
  if around[j]<=mark:
   for x in face[j]&B:
    if all(i in A and sum(edges[i])-x not in S for i in star[x]&around[j]):
     if verbose:print('cross',x,j,mark)
     return True
 return False
def main():
 total=Counter()
 for a in range(2):
  for k in range(1,4):
   for u in sorted(set(cases(a,k,0))):
    if sum(j//2==l//2 for i,j,l in u[3])>1-a:
        total["origin"]+=1
        continue
    if cross(u):
        total["cross"]+=1
        continue
    for kind in range(2):
        if any(run(*tup(u,i,kind))[0]for i in range(k)):
            total["base" if not kind else "extended"]+=1
            break
    else:raise RuntimeError(("survivor",u))
 print("Two-face cases",sum(total.values()),dict(total))
 def shift(z):return tuple((x,y-500,h) for x,y,h in z)
 assert M[7]==(500,500,0)
 for other,name in [(0,'skew'),(2,'antipodal')]:
    # Without a face centre, use M[7] as anchor, adjusting y here
    # and x in pairtest.cpp. Otherwise anchor at the indicated F.
    ask=shift([M[other],M[other]]),shift(sorted(set(M+F)-{M[other],M[7]}))
    checks=[ask]
    for j in J:
        e,f,v=next(g for g in G if g[1][j]==1)
        both=(M[e[7]],M[e[other]])
        checks.append((both,tuple(sorted(set(M+F)-{F[1],*both}))))
    for t in checks:
        if not run(*t)[0]:raise RuntimeError((name,t))
    print("Seven",name,"pair checks passed")
 p0.stdin.close()
 if p0.wait()!=0:raise RuntimeError("checker exit")
if __name__=='__main__':main()
