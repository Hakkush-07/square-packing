"""Exhaust the local charge obstructions and reconstruct both saturated censuses.

Enumerate contributors to both faces first. Choose single assignments,
then paired faces, and split the contributors into groups and arrows last.
Use actual endpoints even on faces containing a repeated midpoint.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

sys.path[:0] = [str(HERE.parent/p) for p in ("grouped","forced-points")]
import enum3 as e
import groups
import pairs

if not __debug__:
    raise SystemExit("Enable assertions")


def face_states():
    # Each edge has either no charge, a face assignment here, a group
    # or an arrow at one of its two ends. Keep track of directions.
    face = e.face[1]
    for bits in range(16):
        corners = {v for i,v in enumerate(sorted(face)) if bits & (1<<i)}
        options = [[None,'F',*((r,v) for r in 'GA' for v in e.edges[i] if v not in corners)]
                   for i in sorted(e.around[1])]
        for state in product(*options):
            if state.count('F')>1:
                continue
            u = {i for i,r in zip(sorted(e.around[1]),state) if r=='F'}
            g,a = ({i:r[1] for i,r in zip(sorted(e.around[1]),state) if r and r[0]==t}
                   for t in 'GA')
            if len(set(g.values()))==len(g) and set(g.values()).isdisjoint(a.values()):
                yield corners,g,a,u


def local():
    seen = Counter()
    for corners,g,a,u in face_states():
        n = len(corners)+len(g)+len(a)+len(u)
        assert len(a) <= 2*(4-len(corners)-len(g))
        if n>5:
            assert n==6
            # At a single assignment two opposite arrows occupy
            # the entire pair of segments it has to meet.
            if u and any(e.opposite[i,1] in a for i in a):
                seen['opposite']+=1
            elif len(a)==4:
                assert len(corners)==2
                assert all(e.opposite[i,1] in a for i in a)
                assert all(len(set(e.edges[i]) & corners)==1 for i in a)
                assert len(set(a.values()))==2
                seen['cross']+=1
            else:
                edge, = u
                v, = set(a.values())
                assert a.keys()==e.star[v] & e.around[1]
                assert set(e.edges[edge]) <= corners | set(g.values())
                if g:
                    assert len(corners)==2 and len(g)==1
                    seen['one group']+=1
                else:
                    assert len(corners)==3 and set(e.edges[edge])<=corners
                    seen['two arrows']+=1
        charged = g.keys() | a.keys() | u
        # With opposite midpoints the repeated tile owns the face
        # centre by convexity. With adjacent ones and no centre it
        # supplies an endpoint shift by natural incidence.
        if not u and charged.isdisjoint({4,7}):
            assert n<=4
        if charged.isdisjoint(e.X) and n>=5:
            for v in {3,5,7}-corners-set(g.values()):
                assert n==5 and len(corners)==3 and len(u)==len(a)==1 and not g
                i, = a
                assert v==a[i] and v!=7
                j, = e.X & e.star[v]
                assert set(e.edges[j])-{v} <= corners
                assert e.star[v]&e.around[1]=={i,j}
                # Both marks at v cannot be a triple. The second
                # midpoint of D is not at v, excluding the half-wing.
                assert not ((e.X-{j}) & e.star[v])
                seen['common deficit']+=1
    assert len(seen)==5
    print('PASS all excess-charge and missing-centre alternatives',dict(seen))


def repeated():
    count = Counter()
    for i,j in combinations(e.I,2):
        if e.star[e.edges[i][0]] & {j} or e.star[e.edges[i][1]] & {j}:
            assert any({E[i],E[j]}==e.X for E,_,_ in e.G)
            count['adjacent']+=1
        elif any({i,j} <= around for around in e.around):
            f, = [f for f in e.J if {i,j} <= e.around[f]]
            assert e.mean((e.M[i],e.M[j]))==e.F[f]
            assert any({E[i],E[j]}=={4,7} and F[f]==1 for E,F,_ in e.G)
            count['opposite']+=1
        else:
            t, = [k for k in (0,2) if any({E[i],E[j]}=={k,7} for E,_,_ in e.G)]
            count[t]+=1
    assert count == {'adjacent':24,'opposite':12,0:24,2:6}
    assert e.M==pairs.M and e.F==pairs.F and e.G==pairs.G


def split(S,W,k,m,required):
    for h in range((14-2*m-k)//2+1):
        for keys in combinations(sorted(W),h):
            arrows = W-set(keys)
            if any(e.opposite[i,j] in arrows for j in required for i in e.around[j]&arrows):
                continue
            for targets in product(*(S.intersection(e.edges[i]) for i in keys)):
                if len(set(targets))<h:
                    continue
                free = S-set(targets)
                if not all(free.intersection(e.edges[i]) for i in arrows):
                    continue
                if any(e.star[v]<=arrows and not {v^a for a in e.axes}&S for v in free):
                    continue
                yield arrows,dict(zip(keys,targets)),free


def saturated(m,b=0):
    """m=4 has no double owner. m=5 has the two fixed edges 7 and 10.
    b is the number of centres in D, not a face index."""
    double = m==5
    active = e.single_edges if double else e.I
    views = e.G2 if double else e.G
    total = set()
    for a in (0,1):
        for corners in combinations(sorted(e.V),8-m+a):
            if any(tuple(sorted(V[v] for v in corners))<corners for _,_,V in views):
                continue
            S = set(corners)
            possible = [i for i in active if S.intersection(e.edges[i])]
            # Arrows and groups are exactly the edges contributing twice.
            for size in range(len(possible)+1):
                for ww in combinations(possible,size):
                    W = set(ww)
                    need = [5-len(e.face[f]-S)-len(e.around[f]&W)-
                            int(double and f==1 and not b) for f in range(6)]
                    if not set(need)<={0,1}:
                        continue
                    required = {f for f in e.J if need[f]}
                    k = len(active-W)-len(required)
                    if k<0 or len(required)+2*k+3*a+b!=6:
                        continue
                    choices = list(split(S,W,k,m,required))
                    if not choices:
                        continue
                    for js in product(*(e.around[f] & (active-W) for f in required)):
                        if len(set(js))!=len(js):
                            continue
                        U = dict(zip(js,required))
                        left = sorted(active-W-U.keys())
                        assert len(left)==k
                        for tags in permutations(e.J-required,2*k+b):
                            if a and len({f//2 for f in e.J-required-set(tags)})!=3:
                                continue
                            P = dict(zip(left,zip(tags[:2*k:2],tags[1:2*k:2])))
                            if any(f>g for f,g in P.values()):
                                continue
                            for A,G,free in choices:
                                if double:
                                    if not b and free.isdisjoint({3,5,7}):
                                        continue
                                    total.add(e.canon(S,A,U,P,G,tags[-1] if b else -1))
                                else:
                                    total.add(groups.canon(S,A,U,P,G))
    return total


def four():
    all_rows = saturated(4)
    other = {r for a,k,h in product(range(2),range(4),range(4)) if 2*h+k<=6
             for r in (groups if h else pairs).cases(a,k,h)}
    assert all_rows==other, (len(all_rows-other),len(other-all_rows))
    sizes = Counter((bool(r[3]),bool(r[4])) for r in all_rows)
    assert sizes=={(False,False):7,(False,True):70,(True,False):303,(True,True):993}
    print("PASS",len(all_rows),"four-miss layouts")
    return all_rows


def extra_charge(row):
    # D misses all centres and the other five faces already have five
    # units. Try its natural assignment on each of the two side faces.
    S,A,U,P,G,j = row
    ordinary = e.V-set(S)
    free = set(S)-set(dict(G).values())
    assert j==-1 and free & {3,5,7}
    for i,f in ((7,3),(10,5)):
        local = e.around[f]
        remaining = set(e.edges[i]) & free
        assert len(remaining)<=1
        if not remaining:
            continue
        v, = remaining
        u = {k for k,h in U if h==f}
        a = set(A)&local
        g = set(dict(G))&local
        c = len(e.face[f]&ordinary)
        assert c>=2 and c+len(u)+len(a)+len(g)==5
        # Full rectangle pair. These are precisely the four local
        # obstructions, with no requirement on midpoints off this face.
        new = a|{i}
        if len(new)==4:
            assert c==2 and not g and not u
            assert all(len(set(e.edges[k])&free)==1 for k in new)
        elif len(new)==3:
            assert u and any(e.opposite[k,f] in new for k in new)
        else:
            assert len(new)==2 and new==local&e.star[v] and len(u)==1
            assert c+len(g)==3 and len(g)<=1
        # A complete triple would spend v. When arrows are still
        # possible, the other target gets both of them and the single
        # group test needs just the outward .2 point on this face.
        if all(set(e.edges[k]) & (free-{v}) for k in A):
            t, = (free-{v}) & e.face[f]
            assert c==2 and not g and len(u)==1 and a==local&e.star[t]
    # The two half rectangles must terminate at the common vertex.
    if 7 in free:
        if 6 in ordinary:
            assert 11 in A and set(e.edges[11]) & free=={7}
        else:
            assert {2,3}<=ordinary and {6,11}<=set(A) and (5,3) in U


def five():
    for b in (0,1):
        rows = saturated(5,b)
        assert rows=={r for (_,t,_,_),rs in e.opts() if t==b for r in rs}
        if not b:
            for row in rows:
                extra_charge(row)
        print("PASS",len(rows),"five-miss layouts with",b,"centre in D")


def main():
    local()
    repeated()
    four()
    five()


if __name__=='__main__':
    main()
