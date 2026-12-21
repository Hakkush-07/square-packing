"""Validate paired owner searches and propagation in the saturated four-miss census."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import boards
from boards import groups, pairs
import enum3 as e
import points
from arrows import first_face, patch
from inputs import M, F, X, roots, triple, wings
from cycles import send, perpendicular


@lru_cache(None)
def rotate(f,p):
    return points.view(f,p)


def owners(row):
    S,A,U,P,D = row
    known = {i:points.hull([M[i],F[f],F[g]]) for i,f,g in P}
    known.update({i:points.hull([M[i],F[f]]) for i,f in U})
    known.update({i:points.wing(i) for i in A})
    known.update({i:points.wing(i,v)|triple(v) for i,v in D})
    assert set(known)==e.I
    known.update({12+v:points.corner(v) for v in e.V-set(S)})
    remaining = set(F)-set().union(*known.values())
    if remaining:
        assert len(remaining)==3 and all(tuple(-x for x in p) not in remaining for p in remaining)
        known[20] = points.hull([(0,0,0),*remaining])
    assert len(known)==16
    return known


def width(known,i,yes,no):
    # Test this pair, in a single coordinate system for all points.
    require = {X,*yes}
    assert len(no)<=64 and len(require)==3
    others = set().union(*(ps for j,ps in known.items() if j!=i))
    for _,F0,_ in e.G:
        f = tuple(F0)
        if require<={rotate(f,p) for p in known[i]} and set(no)<={rotate(f,p) for p in others}:
            return
    raise AssertionError((i,yes,no))


def deficiency(row):
    S,A,U,P,D = row
    T,H,linked = groups.prepare(row)
    assert T==set(S)-set(dict(D).values())
    for i,v in D:
        f, = [f for f in e.J if v in e.face[f] and i not in e.around[f]]
        targets = T & e.face[f]
        arrows = e.around[f] & set(A)
        perps = set(dict(D)) & e.around[f]
        if len(targets)==2:
            assert arrows==e.around[f] and i not in H
            assert all(len(targets & set(e.edges[j]))==1 for j in arrows)
            continue
        t, = targets
        assert arrows==e.star[t]&e.around[f] and len(perps)<=1
        k, = [k for k,l in U if l==f]
        if (v^t).bit_count()==2:
            assert i not in H
        elif perps:
            g, = perps
            if v in e.edges[k]:
                assert linked[i]==(k,g) and i in H
                assert dict(D)[g] in e.edges[g] and dict(D)[g] not in e.edges[k]
            else:
                assert i not in H
        else:
            assert i in H
    return H


def propagate(row,H,known):
    S,A,singles,P,D = row
    U,G = dict(singles),dict(D)
    free = set(S)-set(G.values())
    for i in G.keys()-H:
        known[i] |= wings(i)
    queue = [(i,200) for i in U if set(e.edges[i]).isdisjoint(free)]
    seen = set()
    for i,d in queue:
        if (i,d) in seen:
            continue
        seen.add((i,d))
        possible = []
        for j in perpendicular(i,U[i]):
            p = send(i,U[i],j,d)
            blocked = j in A or (j in G and (j not in H or G[j] in e.edges[i] or not d))
            if blocked:
                # Relation to an actual rectangle, including the
                # intermediate point at one half of a wing.
                assert p in known[j] or (d==100 and
                    {send(i,U[i],j,k) for k in (0,200)}<=known[j])
            else:
                possible.append((j,p))
        if len(possible)!=1:
            continue
        j,p = possible[0]
        known[i] |= points.hull([M[i],F[U[i]],p])
        if j in U:
            queue.append((j,max(0,d-100)))
    # Exercise every propagation input the driver can issue. Stop at
    # the last pair. This callback does not determine search outcomes.
    visits = 0
    def inspect(yes,no):
        nonlocal visits
        width(known,P[visits][0],yes,no)
        visits += 1
        return (visits==len(P),)
    result = groups.advanced(row,inspect)
    assert visits==len(P) or (result in ('fixed','face') and not visits)
    if result=='fixed':
        assert any(set(e.edges[i]).isdisjoint(free) and all(
            j in A or j in G and (j not in H or G[j] in e.edges[i])
            for j in perpendicular(i,f)) for i,f in U.items())
    if result=='face':
        assert any(perpendicular(i,f)<=set(A)|(G.keys()-H) for i,f in U.items())
    return visits


def side():
    a, = roots('side',X,'grouped')
    assert a[0]-set(F+M)-{(600,600,z) for z in (-500,500)}=={
        (520,w,-250) for w in (0,100,150,200,250)}
    probes = {(505,w,-230) for w in (0,150,250,300,320)}
    both = points.corner(3)|points.wing(3)|points.wing(4)|set(F+M)|{(500,520,500)}
    assert {frozenset(no-both) for no,_ in roots('mixedside',X,'grouped')}=={
        frozenset(probes|{p}) for p in triple(7)-{(600,600,500)}}
    # The exceptional mixed side is on edge 10. The orthogonal
    # neighbours of edge 7 on y+ are 5 (group) and 11 (arrow).
    assert perpendicular(10,1)=={4,7} and perpendicular(7,3)=={5,11}
    for j,(no,_) in enumerate(roots('facing',X,'grouped')):
        assert first_face(no,bool(j))=={M[10]}
        assert {p for p in no if patch(7,p)}<=triple(7)|{(600,500,500)}


def main():
    # The repeated tile never changes the target count on the
    # perpendicular face of a group in the common-centre rows.
    for _,rows in e.opts():
        for row in rows:
            if row[-1]==1 and row[4]:
                deficiency(row[:-1])
    calls = later = 0
    for row in sorted(boards.four()):
        S,A,U,P,D = row
        H = deficiency(row) if D else set()
        if not P:
            continue
        known = owners(row)
        for n,(i,f,g) in enumerate(P):
            for variant in range(3 if D else 2):
                test = groups if D else pairs
                width(known,i,*test.tup(row,n,variant))
                calls += 1
        if D:
            later += propagate(row,H,known)
    side()
    print("PASS",calls,"initial and",later,"propagated pair inputs in the four-miss census")


if __name__=='__main__':
    main()
