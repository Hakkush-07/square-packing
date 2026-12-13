"""Nonadjacent case. Every face tile is assumed to hold just one midpoint.
The 4 directed tiles may use further midpoints, which we forget.
"""
from itertools import combinations, product, permutations


axes = (1,2,4)
V = set(range(8))
edges = [(x,x+d) for x in sorted(V) for d in axes if not x&d]
I = set(range(12))
face = [{x for x in V if x&d == t} for d in axes for t in (0,d)]
J = set(range(6))
around = [{i for i in I if set(edges[i]) <= f} for f in face]
incident = [{j for j in J if i in around[j]} for i in I]
star = [{i for i in I if x in edges[i]} for x in range(8)]
opp = {(i,j):next(k for k in around[j] if not set(edges[k]) & set(edges[i]))
       for i in I for j in incident[i]}
perp = {(i,j):around[j]-{i,opp[i,j]} for i,j in opp}

def normal(S,W,U):
    # W maps directed edges to receivers (8 marks the exceptional triple).
    # U maps the other edges to faces (6 marks an edge with several faces).
    forms = []
    for p in permutations(axes):
        for r in V:
            v = [sum(p[i] for i,d in enumerate(axes) if x&d)^r for x in range(8)]
            e = [edges.index(tuple(sorted((v[x],v[y])))) for x,y in edges]
            j = [face.index({v[x] for x in f}) for f in face]
            forms.append((tuple(sorted(v[x] for x in S)),
                          tuple(sorted((e[i],v[w] if w<8 else 8) for i,w in W.items())),
                          tuple(sorted((e[i],j[f] if f<6 else 6) for i,f in U.items()))))
    return min(forms)

def display(c):
    def corner(x): return ''.join('+' if x&d else '-' for d in axes)
    def edge(i): return ''.join(a if a==b else '0' for a,b in zip(*(corner(x) for x in edges[i])))
    def label(j): return 'xyz'[j//2]+'-+'[j%2]
    S,W,U = c
    return (' '.join(corner(x) for x in S)+' | '+
          ' '.join(edge(i)+'>'+(corner(x) if x<8 else '*') for i,x in W)+' | '+
          ' '.join(edge(i)+':'+(label(j) if j<6 else '?') for i,j in U)+' | '+' '.join(edge(i)for i in I-{i for i,x in W+U}))
def cases(ns):
 for s in ns:
  S={0,s}
  for A in combinations(set.union(*(star[x]for x in S)),4):
   R=set(A)
   for ends in product(*(set(edges[i])&S for i in A)):
    W=dict(zip(A,ends))
    if any(ends.count(x)==3 for x in S):continue
    for assigned in product(*(around[j]-R for j in range(6))):
     if len(set(assigned))!=6:continue
     U={i:j for j,i in enumerate(assigned)}
     if any(perp[i,j]<=R for i,j in U.items()):continue
     yield S,W,U
def pairs(S,W):
 for j in J:
  for x in face[j]&S:
   if all(W.get(i)==x and sum(edges[i])-x not in S for i in around[j]&star[x]):
    yield j,x,[(opp[i,j],next(iter(set(edges[opp[i,j]]) & set(x^d for d in axes)))) for i in around[j]&star[x]]
def fail(S,W,U):
 P={(i,x)for i in W for x in edges[i]}
 T=set()
 def p(i,x):return (i,x) in P
 while True:
  prev=len(P)
  for i,j in U.items():
   if set(edges[i])&S:continue
   k=opp[i,j]
   for x in edges[i]:
    y=sum(edges[i])-x
    r,=star[x]&perp[i,j];l,=star[y]&perp[i,j]
    xx=sum(edges[r])-x
    if (k in W and r in W) or (p(k,xx) and all(p(l,q) for q in edges[l])):
      P.add((i,x))
    if k in W and p(l,y):T.add((i,x))
  if len(P)==prev:break
 return any(all(e in P|T for e in B) for j,x,B in pairs(S,W))
for s, counts in [(3,(25,5)),(7,(42,22))]:
    res={normal(*t) for t in cases([s])}
    rest=[t for t in res if not fail(set(t[0]),dict(t[1]),dict(t[2]))]
    print('distance', bin(s).count("1"), 'before',len(res),'after',len(rest))
    assert (len(res),len(rest))==counts
    for c in sorted(rest):print(display(c))
