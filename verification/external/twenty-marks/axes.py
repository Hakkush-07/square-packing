"""Integer check for 19 points, using only cubes with an axis-parallel edge.

Faces are signed coordinate indices. Vertices are triples of faces, edges pairs.
For a singly occupied edge use its strict face (a signed integer) or SHARED.
For a multiply occupied edge allow both strict labels and a shared point.
This grants extra incidences and can only increase the list of survivors.
"""
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter

faces = (-1, 1, -2, 2, -3, 3)
vertices = tuple(frozenset(v) for v in product((-1,1),(-2,2),(-3,3)))
edges = tuple(frozenset(e) for e in combinations(faces,2) if sum(e))
star = {v:tuple(e for e in edges if e<=v) for v in vertices}
slabs = {f:tuple(e for e in edges if f in e) for f in faces}
corners = {f:tuple(v for v in vertices if f in v) for f in faces}
MISSING, SHARED, MULTIPLE = 0, 7, 8

@lru_cache(None)
def local(v,k,marked,counts):
    """Compatible triples of edge labels at v with k corner points."""
    ev=star[v]
    missing=[e for e,n in zip(ev,counts) if not n]
    # The U labels and the W labels forced on missing incident edges.
    Usets=[]
    for size in range(4):
        for U in combinations(v,size):
            U=set(U)
            if len(U)+sum(not e<=U for e in missing)<=k:
                Usets.append(U)
    options=[]
    for e,n in zip(ev,counts):
        if n==0:options.append((MISSING,))
        elif n==1:options.append(tuple(e)+(SHARED,))
        else:options.append((MULTIPLE,))
    good=[]
    for t in product(*options):
        role=dict(zip(ev,t))
        need=set()
        for f in v-marked:
            p,q=[e for e in ev if f in e]
            for i,j in [(p,q),(q,p)]:
                if role[i] not in (f,SHARED,MULTIPLE) and role[j] not in (f,MULTIPLE):
                    need.add(f)
        if any(need<=U for U in Usets):good.append(t)
    return good

def assign(remaining,possible,chosen):
    if not remaining:
        yield chosen
        return
    v=min(remaining,key=lambda v:(-sum(e in chosen for e in star[v]),len(possible[v])))
    for t in possible[v]:
        d=dict(zip(star[v],t))
        if all(e not in chosen or chosen[e]==r for e,r in d.items()):
            yield from assign(remaining-{v},possible,chosen|d)

def check(p,A,c,b,holes,r):
    assert p==0 and all(c[v]==1 for v in vertices)
    # The only possible central corner points are at unused vertices.
    unused=[v for v in vertices if not any(e<=v for e in holes)]
    shared={e for e in edges if r[e] in (SHARED,MULTIPLE)}
    if len(A)==2:
        f,g=A
        assert abs(f)!=abs(g)
        assert shared<={frozenset(A),frozenset((-f,-g))}
        assert all(-f in v and -g in v for v in unused)
        return 2
    assert len(A)==1
    f,=A
    assert all(-f in v for v in unused)
    assert all(-f in e for e in shared)
    # The four tiny displaced rotations force all four edges of -f.
    if shared!=set(slabs[-f]):
        return 1
    assert all(n<=1 for n in b.values())
    # All edges at the other x face parallel to one axis are missing.
    assert len(holes)==2
    h,k=holes
    assert f in h and f in k
    j,=h-{f}
    assert -j in k
    # On the four edges parallel to x the radial j-axis is strict.
    for e in edges:
        if f not in e and -f not in e:
            assert r[e] in (j,-j)
    return 0

def exhaust(visit=None):
    total=Counter()
    for size in range(len(edges)+1):
        for holes in combinations(edges,size):
            base={v:max(1,sum(e<=v for e in holes)) for v in vertices}
            left=[e for e in edges if e not in holes]
            budget=19-sum(base.values())-len(left)
            for p in range(budget+1):
                for a in range(budget-p+1):
                    for nc in range(budget-p-a+1):
                        nb=budget-p-a-nc
                        for dc in combinations_with_replacement(vertices,nc):
                            c={v:base[v]+dc.count(v) for v in vertices}
                            for db in combinations_with_replacement(left,nb):
                                b={e:int(e in left)+db.count(e) for e in edges}
                                gaps={f:7-sum(c[v] for v in corners[f])-sum(b[e] for e in slabs[f]) for f in faces}
                                if sum(max(0,x) for x in gaps.values())>a:continue
                                for A in combinations_with_replacement(faces,a):
                                    if any(A.count(f)<gaps[f] for f in faces):continue
                                    total['after slabs']+=1
                                    opt={v:local(v,c[v],v.intersection(A),tuple(b[e] for e in star[v])) for v in vertices}
                                    if not all(opt.values()):continue
                                    ok=False
                                    for r in assign(set(vertices),opt,{}):
                                        ok=True
                                        branch=check(p,A,c,b,holes,r)
                                        if visit is not None:
                                            visit(A,b,holes,r)
                                        total['labels, A='+str(a)]+=1
                                        if branch==0:total['final diamond test']+=1
                                    if ok:total['layouts, A='+str(a)]+=1
    return total
if __name__=='__main__':
    print(dict(exhaust()))
