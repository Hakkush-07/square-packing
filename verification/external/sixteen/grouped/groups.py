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
perp={(i,j):around[j]-{i,r} for (i,j),r in opp.items()}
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


def prepare(c):
 S,A,U,P,D=c
 U=dict(U);D=dict(D);W=set(A);Q={i for i,j,l in P}
 T=set(S)-set(D.values())
 H=set()          # grouped tiles still allowed to lack rectangles
 paired={}        # perpendicular faces carrying a second grouped edge
 for i,x in D.items():
    j,=[j for j in J if x in face[j] and i not in around[j]]
    targets=T&face[j]
    if len(targets)==2:
       assert len(set(A)&around[j])==4
       continue
    assert len(targets)==1
    t,=targets
    assert set(A)&around[j]==star[t]&around[j]
    L,=[e for e,f in U.items() if f==j]
    if (x^t).bit_count()!=1:continue
    if set(D)&around[j]:
       if x not in edges[L]:continue
       g,=set(D)&around[j]
       paired[i]=(L,g)
    H.add(i)
 return T,H,paired

def nozero(c):
 S,A,U,P,D=c
 T,H,pairs=prepare(c)
 D=dict(D);U=dict(U)
 B=V-set(S)
 for size in range(1,len(H)+1):
  for chosen in combinations(H,size):
   L=set(chosen)
   if any(g not in L or g in pairs for i,(e,g) in pairs.items() if i in L):continue
   protected={e:D[i] for i,(e,g) in pairs.items() if i in L}
   R={i for i,j in U.items() if any(v in L and D[v] not in edges[i] for v in perp[i,j])}
   if any(not perp[i,j]&(L|R) for i,j in U.items()):continue
   if any(not any(v in R and (v not in protected or protected[v] in edges[i]) for v in perp[i,j])
          and i not in R and not set(edges[i])&T for i,j in U.items()):continue
   if any(set(edges[i])<=B and opp[i,j] in A and perp[i,j]&set(D)
          and perp[i,j]&((set(U)-R)|set(A)) for i,j in U.items()):continue
   raise RuntimeError(('unresolved',c,chosen))

def advanced(c, test=run):
 S,A,U,P,D=c
 T,H,pairs=prepare(c)
 U=dict(U);D=dict(D);Q={i for i,j,l in P}
 R={i:[v for v in perp[i,j] if v in H and D[v] not in edges[i] or v in U or v in Q]
      for i,j in U.items() if not set(edges[i])&T}
 if any(not v for v in R.values()):return "fixed"
 if any(not perp[i,j]&(H|set(U)|Q) for i,j in U.items()):return "face"
 for idx in range(len(P)):
  e,f,v=next((e,f,v) for e,f,v in G if f[P[idx][1]]==1)
  inc,avoid=tup(c,idx,2)
  avoid=list(avoid)
  add=[]
  for i in set(D)-H:
   z=M[e[i]]
   for r in range(3):
    if z[r]:
     for off in [-200,200]:
      add.append(tuple(b if b and l!=r else (b*6//5 if b else off) for l,b in enumerate(z)))
   for off in [-200,200]:add.append(tuple(b or off for b in z))
  maps={i:[v for v in perp[i,j] if v in H or v in U or v in Q] for i,j in U.items()}
  chains=[(i,2,r) for i,r in R.items()]
  seen=set()
  for i,off,r in chains:
   if (i,off) in seen: continue
   seen.add((i,off))
   if len(r)!=1:continue
   if r[0] in U:chains.append((r[0],max(0,off-1),maps[r[0]]))
   X=F[f[U[i]]];Y=tuple(a-b for a,b in zip(M[e[i]],X));Z=M[e[r[0]]]
   t=tuple(z*6//5 if x else y*off//5 if y else z for x,y,z in zip(X,Y,Z))
   add.extend([t,mean([X,t]),mean([M[e[i]],t])])
  av=tuple(list(dict.fromkeys(avoid[:15]+add+avoid[15:]))[:64])
  if test(inc,av)[0]:return "propagated"
 # Five final patterns. Interchange the last axes if needed.
 assert len(P)==1
 swap=inc[0][1]!=0
 def co(p): return (p[0],p[2],p[1]) if swap else p
 assert tuple(map(co,inc))==((500,0,500),(0,0,-500))
 i,=[i for i in U if co(F[f[U[i]]])==(0,500,0)]
 u=co(M[e[i]])
 assert u[0]==0 and abs(u[2])==500
 def check(points):
    for p in points:
       if not test(inc,(co(p),)+av[:63])[0]:raise RuntimeError(('side',c,p))
 check([(250,520,u[2]*w//500) for w in [0,100,150,200,250]])
 if T&set(edges[i]):
    expected=((0,1,2,7),(0,1,2,3,4,11),((6,0),(7,3),(9,5),(10,1)),((8,2,4),),((5,2),))
    assert c==expected and i==10 and u[2]==500
    check([(230,505,w) for w in [0,150,250,300,320]])
    return "side and mixed"
 return "side"

def main():
 if not __debug__:raise RuntimeError("Enable assertions")
 zero=Counter()
 for a in range(2):
  for h in range(1,4):
   for u in sorted(set(cases(a,0,h))):
    nozero(u)
    zero[a,h]+=1
 print("Single-face cases",sum(zero.values()),dict(zero),flush=True)
 total=Counter()
 for a in range(2):
  for k in range(1,4):
   for u in sorted({q for h in range(1,(6-k)//2+1) for q in cases(a,k,h)}):
    if sum(j//2==l//2 for i,j,l in u[3])>1-a:
        total["origin"]+=1
        continue
    if cross(u):
        total["cross"]+=1
        continue
    for kind in range(3):
        if any(run(*tup(u,i,kind))[0]for i in range(k)):
            total["base" if not kind else "extended"]+=1
            break
    else:total[advanced(u)]+=1
 print("Two-face cases",sum(total.values()),dict(total))
 p0.stdin.close()
 if p0.wait()!=0:raise RuntimeError("checker exit")
if __name__=='__main__':main()
