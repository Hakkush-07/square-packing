"""Local incidence check for a hypothetical hitting set of size 19."""
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache

# Vertices use three bits.  Signed faces are numbered 0,1 (x), 2,3 (y),
# 4,5 (z), with the positive sign second.
V=range(8)
F=range(6)
edges=[(x,x^(1<<i)) for x in V for i in range(3) if not x&(1<<i)]
I=set(range(12))
face=[{x for x in V if (x>>(j//2))%2==j%2} for j in F]
around=[{e for e in I if set(edges[e])<=face[j]} for j in F]
at=[tuple(e for e in sorted(I) if x in edges[e]) for x in V]
side=[tuple(j for j in F if e in around[j]) for e in sorted(I)]
vface=[tuple(j for j in F if x in face[j]) for x in V]

# Each B point is strict (one face), or shared (both).  A duplicated
# edge may be granted strict service on both faces.
empty=((),())
def options(e,n):
    j,k=side[e]
    if n==0:return [empty]
    if n==1:return [((j,),(j,)),((k,),(k,)),((j,k),())]
    return [((j,k),(j,k))]

@lru_cache(None)
def allowed(x,k,active,counts):
    # List triples of edge roles consistent with the k corner points.
    E=at[x]
    missing=[e for e,n in zip(E,counts) if not n]
    # U marks supplied by a corner point with two equalities.
    # A missing edge needs one W unless both its incident faces have U.
    possible=[]
    for n in range(4):
        for U in combinations(vface[x],n):
            if n+sum(not set(side[e])<=set(U) for e in missing)<=k:
                possible.append(set(U))
    triples=[]
    for roles in product(*(options(e,n) for e,n in zip(E,counts))):
        force=set()
        for j in active:
            i,h=[p for p in range(3) if E[p] in around[j]]
            for l,m in [(i,h),(h,i)]:
                if j not in roles[l][0] and j not in roles[m][1]:
                    force.add(j)
        if any(force<=U for U in possible):
            triples.append(roles)
    return triples

def compatible(L,roles,Ldata):
    if not L:
        # The residual cases have x- and y- marked. A B point can be
        # on the central cube only when it is shared, i.e. both radial
        # coordinates have magnitude .5. Check every compatible assignment.
        shared = {edges[e] for e, (weak,strict) in roles.items()
                  if weak and not strict}
        assert shared <= {(0,4),(3,7)}, shared
        return True
    found=False
    x=L[0]
    for triple in Ldata[x]:
        if all(e not in roles or roles[e]==r for e,r in zip(at[x],triple)):
            if compatible(L[1:],roles|dict(zip(at[x],triple)),Ldata):found=True
    return found

def solve(C,P,A):
    B=19-C-P-A
    patterns=[(),(0,),(0,1),(0,2),(0,0)]
    if A==3:patterns=list(combinations_with_replacement(F,3))
    tested=0
    survivors=[]
    for m in range(12-B,C//2+1):
        for M in combinations(sorted(I),m):
            M=set(M)
            base=[max(1,len(set(at[x])&M)) for x in V]
            if sum(base)>C:continue
            for D in combinations_with_replacement(sorted(I-M),B-12+m):
                b=[int(e not in M)+D.count(e) for e in sorted(I)]
                for extra in combinations_with_replacement(V,C-sum(base)):
                    c=[base[x]+extra.count(x) for x in V]
                    for marks in patterns:
                        if len(marks)!=A:continue
                        if any(marks.count(j)+sum(b[e] for e in around[j])
                          +sum(c[x] for x in face[j])<7 for j in F):continue
                        tested+=1
                        Ldata=[allowed(x,c[x],tuple(j for j in vface[x] if j not in marks),
                                  tuple(b[e] for e in at[x])) for x in V]
                        if all(Ldata) and compatible(sorted(V,key=lambda x:len(Ldata[x])),{},Ldata):
                            survivors.append((tuple(sorted(M)),D,extra,marks))
    print((C,P,A,B),tested,len(survivors),flush=True)
    return survivors
if __name__=='__main__':
    outcomes=[]
    print("   C  P  A  B      after slabs, after roles")
    for C in range(8,13):
        for P,A in product(range(4),repeat=2):
            if 2*P+A<2:continue
            if 2*(P+A)+C>14:continue
            for M,D,extra,marks in solve(C,P,A):
                assert (C,P,A,marks)==(8,0,2,(0,2)) and not D and not extra
                pairs=tuple(edges[i] for i in M)
                print("missing",pairs)
                outcomes.append(pairs)
    assert outcomes==[
        ((0,1),(2,6),(4,5)),
        ((0,2),(1,5),(4,6)),
        ((0,4),(1,5),(2,6))]
