"""Independent check of the 19-point obstruction.

Use signed faces, no symmetry reduction, direct completion of the testing
requirements by the six possible useful labels of each corner point.
No imports from counts.py. Run with python3 independent.py.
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
# A test is one of two choices of radial axis at an endpoint of a missing
# edge (tag E) or one of two choices of shifted side on a face (tag F).
@lru_cache(None)
def local(v,k,marked,counts):
    labels=[]
    ev=star[v]
    for e in ev:
        labels.append({('E',e,f) for f in e})   # one equality
    for f in v:
        labels.append({('E',e,f) for e in ev if f in e} |
                      {('F',f,e) for e in ev if f in e}) # two equalities
    cover=[set.union(*m) for m in combinations_with_replacement(labels,min(k,3))]
    # Three one-equality labels, or three two-equality labels, suffice
    # locally when k>=3. The second choice covers all E and F tests.
    options=[]
    for e,n in zip(ev,counts):
        if n==0:options.append((0,))
        elif n==1:options.append(tuple(e)+(7,))  # 7 means shared
        else:options.append((8,))                # 8 means all tests granted
    good=[]
    for t in product(*options):
        role=dict(zip(ev,t))
        need={('E',e,f) for e in ev if role[e]==0 for f in e}
        for f in v-marked:
            p,q=[e for e in ev if f in e]
            for i,j in [(p,q),(q,p)]:
                if role[i] not in (f,7,8) and role[j] not in (f,8):
                    need.add(('F',f,i))
        if any(need<=s for s in cover):good.append(t)
    return good

def assign(remaining,possible,chosen):
    if not remaining:
        yield chosen
        return
    # Pick a vertex with as many determined edges as possible.
    v=min(remaining,key=lambda v:(-sum(e in chosen for e in star[v]),len(possible[v])))
    for t in possible[v]:
        d=dict(zip(star[v],t))
        if all(e not in chosen or chosen[e]==r for e,r in d.items()):
            yield from assign(remaining-{v},possible,chosen|d)

def exhaust():
    total=Counter()
    for size in range(2,7):
        for holes in combinations(edges,size):
            base={v:max(1,sum(e<=v for e in holes)) for v in vertices}
            left=[e for e in edges if e not in holes]
            budget=19-sum(base.values())-len(left)
            # Spend the remaining marks in each of the four regions.
            for p in range(budget+1):
                for a in range(max(0,2-2*p),budget-p+1):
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
                                    total['slabs']+=1
                                    opt={v:local(v,c[v],v.intersection(A),tuple(b[e] for e in star[v])) for v in vertices}
                                    if not all(opt.values()):continue
                                    ok=False
                                    for r in assign(set(vertices),opt,{}):
                                        ok=True
                                        total['labels']+=1
                                        assert p==0 and a==2 and size==3 and nb==nc==0
                                        f,g=A
                                        assert abs(f)!=abs(g)
                                        # Continuous finish in the proof, after sending f,g to -x,-y.
                                        safe={frozenset(A),frozenset((-f,-g))}
                                        assert all(e in safe for e in edges if r[e]==7)
                                        assert all(-f in v and -g in v for v in vertices if all(e not in holes for e in star[v]))
                                    total['layouts']+=int(ok)
    return total
if __name__=='__main__':
    answer=exhaust()
    print('No symmetries used.',dict(answer))
    assert answer['layouts']==36
