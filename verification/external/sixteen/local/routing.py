"""Match each six-miss incidence to a signed local problem.

Labels of a tile with an extra midpoint or shift need not form a minimal
cover. Allow unused marks and test every possible extra label individually.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import enum3 as e
import six


def sides(free):
    return set.union(*(e.star[v] for v in free))


def remainder(free,arrows):
    return {(i,v) for v in free for i in e.star[v] if arrows.get(i)!=v}


def opposite(f,full):
    return any({i,e.opposite[i,f]}<=full for i in e.around[f])


def half(free,w):
    # An exceptional double requires another unassigned midpoint
    # with the same shifted endpoint. A third incoming assignment
    # from an ordinary corner hits the extra .58 points.
    for i,v in w.items():
        for j in e.star[v]-w.keys():
            k, = e.star[v]-{i,j}
            opposite_end, = set(e.edges[k])-{v}
            if k not in w or opposite_end in free:
                yield i,j,k,v
            else:
                assert w[k]==v and opposite_end not in free


def ordinary(free,w,group,aims):
    # This part is used with three face owners in the central case
    # and with six in the nonadjacent case. Each has just one centre.
    central = len(free)==3
    assert 10-len(w)==(3 if central else 6)
    assert not list(half(free,w))
    full = set(w)-{group}
    if group is not None:
        assert list(w.values()).count(w[group])==1
        assert len(free)==3 and all(i in w for i in sides(free))
    remaining = e.I-w.keys()
    # A corresponding pair on a face tile requires its midpoint to
    # be outside w. Both other shifts at this endpoint are occupied.
    candidates = [(i,v) for i,v in remainder(free,w) if i in remaining]
    for i,v in candidates:
        assert e.star[v]-{i}<=full
        assert all(w[j]==v for j in e.star[v]-{i})
        assert all((v^d) not in free for d in e.axes)
        # One midpoint gives an incident face by the mixed test and
        # the full-corner obstruction. With a second use rays.cpp.
    blocked = {f for f in e.J if opposite(f,full)}
    if central:
        if group is not None:
            # The group consumes both spare shifts. Only x+ has an
            # opposite pair. Use grouped then heavyR on y+ and z+.
            assert group==11 and w[group]==7 and blocked=={1}
            assert e.around[1]<=full
            for f in (3,5):
                tr = (lambda p:(p[1],-p[0],p[2])) if f==3 else (lambda p:(p[2],-p[0],p[1]))
                only, = e.around[f]-set(w)
                assert tr(e.M[only])==e.M[7]
                assert tr(e.M[group])==e.M[10] and tr(e.vtx(7))==e.vtx(5)
                assert set(e.edges[only]).isdisjoint(free)
                assert {tr(e.M[i]) for i in full&e.around[f]}=={e.M[3],e.M[4]}
                blocked.add(f)
        assert blocked=={1,3,5}
        # The central tile contains a centre on every axis. The
        # three other face owners need three distinct unblocked faces.
        choices = [set(a) for a in product((0,1),(2,3),(4,5)) if not blocked-set(a)]
        assert choices==[blocked]
    elif blocked:
        return 'opposites'
    forced = {}
    for f in aims:
        assert f not in blocked
        t, = free & e.face[f]
        incoming = e.star[t]&e.around[f]
        assert len(incoming)==2 and incoming<=full and all(w[j]==t for j in incoming)
        assert e.around[f]-incoming<=remaining
        # No corresponding pair: the additional midpoint would
        # have to be incident to f by rays.cpp.
        assert all(i not in e.around[f] for i,v in candidates)
        rest = e.around[f]-incoming
        assert all(not free.intersection(e.edges[j]) for j in rest)
        # With just one in-face midpoint, its missed shifts, both
        # rectangles and all three ordinary patches give modes 0,5.
        assert len(e.face[f]-free)==3
        forced[f] = rest
    left,right = forced.values()
    if left & right:
        assert len(left & right)==1
        return 'same midpoint'
    assert not central and len(remaining-left-right)==4
    spare = remaining-left-right
    # Count the actual matchings, with no hidden use of a midpoint
    # twice. In both cycles every remaining owner has a single edge.
    faces = sorted(e.J-set(aims))
    assignments = [u for u in product(*(e.around[j]&spare for j in faces)) if set(u)==spare]
    assert len(assignments)==2
    for u in assignments:
        for f,i in zip(faces,u):
            if set(e.edges[i])&free:
                v, = set(e.edges[i])&free
                assert (i,v) in candidates
            assert len(e.face[f]-free)==3
    return 'side cycle'


def adjacent(free,w):
    L = sides(free)
    common, = e.star[3]&e.star[7]
    assert common==7
    fs = {1,3}
    pairs = {j:(e.around[j]&L)-{common} for j in fs}
    if len(w)==5:
        assert not list(half(free,w)) and len(remainder(free,w))==1
        (i,v), = remainder(free,w)
        assert i==common
        # The five face owners take F1,F3 together. Up to swapping
        # x,y the pair takes A, then adjextra rules out the negative
        # first coordinate and the spare shift on every remaining tile.
        assert L==w.keys()
        assert e.I-L=={0,1,2,4,6,8,9}
        assert {i for i in e.I-L if e.M[i][0]<0}=={1,2,6,9}
        assert e.around[5]-L=={8,9}
        return 'bridge'
    assert len(w)==4
    missing, = L-w.keys()
    # All four full. Either common is forced twice directly, or
    # the first satellite supplies the last pair for the second one.
    first = next(j for j in fs if pairs[j]<=w.keys())
    second, = fs-{first}
    assert missing==common or missing in pairs[second]
    assert pairs[second]<=w.keys()|{missing}
    for n in (1,2,3):
        for ms in combinations(e.I-w.keys(),n):
            # With one midpoint, only a corner assignment survives
            # the face test. With more, use the two satellite passes.
            if missing not in ms:
                assert set(ms)<=e.I-L
            elif missing!=common:
                assert len(set(ms)-L)==n-1
    for i,j,k,v in half(free,w):
        # Both halves are on outer edges. Only one further shift
        # remains, so at least one face tile has no shifted mark.
        assert k==common and j==missing and k in w
        assert len(remainder(free,w)-{(j,v)})==1
        for f in fs:
            assert len(e.around[f]-L)==1
            assert len(pairs[f] & {i,j})==1
    for i,v in w.items():
        if list(w.values()).count(v)==1:
            # A whole triple consumes both spare marks. The other
            # three arrows must use the opposite available vertex.
            assert e.star[v^4]==w.keys()-{i} and i!=common
            assert e.star[v]-{common,i}=={missing}
            for f in fs:
                assert len(e.around[f]-L)==1
        if i==common:
            # Three non-triple shifts leave no spare shifts. At
            # least one of the parallel pairs remains full.
            assert any(p<=w.keys()-{common} for p in pairs.values())
    return 'satellites'


def main():
    counts = Counter()
    for size in (2,3):
        for C in combinations(e.V,size):
            free = set(C)
            for w in six.directions(free):
                if six.full_corner(free,w):
                    continue
                if size==3:
                    for g in [None]+[i for i in w if list(w.values()).count(w[i])==1]:
                        if six.cross(free,w,g):
                            continue
                        for S,W,G in six.views(free,w,g):
                            if S=={7,3,5}:
                                aims = (2,4)
                            elif S=={7,3,4} and {2,9}<=W.keys():
                                aims = (0,4)
                            else:
                                continue
                            counts[ordinary(S,W,G,aims)] += 1
                            break
                        else:
                            raise AssertionError((C,w,g))
                elif C in e.edges:
                    S,W,_ = next(a for a in six.views(free,w) if a[0]=={3,7})
                    counts[adjacent(S,W)] += 1
                else:
                    assert len(w)==4
                    aims = []
                    for v in C:
                        f, = [j for j in e.J if {i for i in w if w[i]==v}<=e.around[j]]
                        aims.append(f)
                    counts[ordinary(free,w,None,aims)] += 1
    assert counts=={'satellites':108,'bridge':24,'opposites':84,
                    'same midpoint':264,'side cycle':12}
    print("PASS face signs, shared midpoints and adjacent transfers",dict(counts))


if __name__=='__main__':
    main()
