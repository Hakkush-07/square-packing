"""Geometric inputs at six misses, in integer thousandths.

Use the C++ initializers themselves, including the changes between modes.
A target is forced by a search only if every other omitted point is
accounted for and that target was tested in that search.
"""
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import arrays
import enum3 as e
import points

M, F = e.M, e.F
O = (0,0,0)
X, Y, Z = F[1], F[3], F[5]
E = M[7]
PLUS = {1,3,5}
W = (600,600,500)


def shift(p, a=X):
    return tuple(x+y for x,y in zip(p,a))


def triple(v):
    return {tuple(x if i == j else x*6//5 for i,x in enumerate(e.vtx(v))) for j in range(3)}


def wings(i, target=None):
    return {p for p in points.wing(i,target) if max(map(abs,p)) <= 600}


def ends(i):
    a = M[i].index(0)
    return {p for p in wings(i) if abs(p[a]) == 200}


def three(i, v):
    return ends(i) & wings(i,v)


def roots(name, offset=X, directory="midpoints"):
    return [(frozenset(shift(p,offset) for p in no),frozenset(shift(p,offset) for p in yes))
            for no,yes in arrays.roots(directory+'/'+name)]


def check(actual, expected):
    """Check the entire family, not just the number of roots."""
    l = {(a,b) for a,b in actual}
    r = {(frozenset(a),frozenset(b)) for a,b in expected}
    assert l == r, (len(l),len(r),next(iter(l-r),None),next(iter(r-l),None))


def doubles():
    # In mode 0 no transverse shift is present. Otherwise prescribe
    # that shift, forbid the opposite end, and miss the other three.
    transverse = (triple(7) | triple(3)) - {W,(600,600,-500)}
    ev = ends(7)
    extra = (three(10,7) | {M[10],(600,0,500),(500,0,600),
                            (500,600,0),(600,500,0),(500,500,500),
                            (500,580,500),(500,500,580)})
    expected = []
    for p in [None,*transverse]:
        absent = {X,Y} | (transverse - {p})
        if p:
            absent.add((600,600,-500))
        for t in ev:
            if p == (600,500,600) and t[2] < 0:
                expected.extend((absent | {t,x},set()) for x in extra)
            else:
                expected.append((absent | {t},set()))
    check(roots("mainwings",E),expected)
    # The exceptional tile supplies the positive halves of both
    # rectangles, including their sections through each midpoint.
    for i in (7,10):
        assert extra | three(7,7) | {E} >= {
            p for p in wings(i,7) if p[M[i].index(0)] not in (50,125)}
    check(roots("grouped",E),[
        ({X,Y,Z,M[11],(500,600,200),p},set()) for p in (M[10],(500,200,600))])


def intervening():
    # Coordinates (y,-z,x). On the intervening face the owner of
    # the centre can use only its far midpoint. The other three are
    # held by the two arrows and the double (or the triple).
    other = set(F) - {X}
    common = other | points.corner(3) | points.corner(7) | wings(4) | wings(3)
    half, = roots("halfwing")
    assert half[0] <= common | wings(10,5)
    heavy, = roots("heavyR")
    grouped = triple(5) | {M[10],(600,-200,500)}
    assert heavy[0] <= common | points.hull(list(grouped))


def satellites():
    free = {3,7}
    A = e.star[3] | e.star[7]
    other = {M[i] for i in e.I-A}
    L = {M[i] for i in A}
    missing = M[11]
    singles = triple(3) | triple(7)
    banned = (set(F)-{X}) | L
    expected = [(banned,{p,q,r}) for p in singles for q,r in combinations(other,2)]
    expected += [((banned-{missing}) | {t},{p,q,missing})
                 for p,q,t in product(singles,other,ends(11))]
    check(roots("satellite"),expected)
    # Five occupied edges. Exclude a sole common-edge face with the
    # spare shift, then exclude a pair avoiding both A and B.
    taken = set().union(*(wings(i) for i in A)) | (singles - {W})
    tests = roots("adjacent",E)
    assert {hit for _,hit in tests[:7]} == {frozenset({W,p}) for p in other}
    assert all(no <= taken | {Z,F[4]} for no,_ in tests[:7])
    a,b = M[4],M[6]
    assert {hit for _,hit in tests[7:]} == {frozenset({Y,p}) for p in other-{a,b}}
    assert all(no <= L | (set(F)-{X,Y}) | {a,b} for no,_ in tests[7:])
    # Reflect z for the other sign, or exchange x and y for the other face.
    extra = roots("adjextra",O)
    assert {hit for _,hit in extra[:3]} == {
        frozenset({X,Y,a,p}) for p in [b,M[2],M[9]]}
    assert all(no <= L | (set(F)-{X,Y}) for no,_ in extra[:3])
    assert {hit for _,hit in extra[3:]} == {
        frozenset({f,W,p}) for f in (Z,F[0],F[4]) for p in other}
    for no,yes in extra[3:]:
        assert no <= (set(F)-yes) | taken
    # With T taking A, the remaining owner of +z can only use D or G.
    bridge = roots("bridgeT",O)
    supplied = {(250,-300,500),(250,300,500),(250,300,550),(250,-100,550),(175,0,500)}
    assert len(bridge)==len(supplied)
    known = taken | (set(F)-{X,Y}) | {b,M[2]}
    assert {next(iter(no-known)) for no,yes in bridge} == supplied
    assert all(len(no-known)==1 and yes=={X,Y,a} for no,yes in bridge)
    assert e.around[5]-A == {8,9}
    obstacles = (taken | supplied | (set(F)-{Z}) | {e.mean((a,Y))}
                 | set().union(*(points.corner(v) for v in e.V-free)))
    for (no,_),single in zip(roots("bridgeZ")+roots("bridgeP"),(M[8],M[9],None),strict=True):
        # Original axes (X,Y,Z)=(z,-x,-y) before moving the origin to Fz.
        world = {(-y,-z,x) for x,y,z in no}
        assert world <= obstacles | ({single} if single else set())


def main():
    doubles()
    intervening()
    satellites()
    print("PASS double, half-wing, triple, satellite and bridge inputs")


if __name__ == '__main__':
    main()
