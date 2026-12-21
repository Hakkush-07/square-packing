"""Point implications for two directed edges, including the 0.196 cross."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import enum3 as e
from inputs import F, M, W, X, E, O, roots, triple, wings
import points


def rectangle(i,p):
    a = M[i].index(0)
    return abs(p[a])<=200 and any(p[b]==M[i][b] and 250000<=p[c]*M[i][c]<=300000
        for b in range(3) for c in range(3) if len({a,b,c})==3)


def patch(v,p):
    r = [x if y>0 else -x for x,y in zip(p,e.vtx(v))]
    return min(r)==500 and max(r)<=775


def cross(p,swap=False):
    # Convex combination of (.5,-.196,.5) with the y=-.5 patch.
    x,y,z = p
    if swap:
        y,z = z,y
    return (-500<=y<=-196 and x>=500 and z>=500 and
            304*(max(x,z)-500)<=275*(-y-196))


def first_face(omit,swap=False):
    return {p for p in omit if p not in F[2:] and not cross(p,swap)
            and not any(patch(v,p) for v in (3,5,7))
            and not any(rectangle(i,p) for i in (3,4))}


def two_arrows():
    a = roots("twoarrows",X,"forced-points")
    assert len(a)==6
    for mode in (0,5):
        assert first_face(a[mode][0],mode==5)<={M[10]}
    for mode,s in ((3,1),(4,-1)):
        assert first_face(a[mode][0]) <= {
            p for v in (550,600) for p in ((500,v,200*s),(500,-200*s,v))}
    for mode,v in ((1,1),(2,3)):
        allowed = {M[4],M[3],M[10],W,(600,600,-500),(550,200,500)} | (set(F)-{X})
        assert {(x,y,z) for x,y,z in a[mode][0] if not rectangle(3,(x,y,z))
                and not any(patch(t,(x,y,z)) for t in e.face[1]-{v})} <= allowed
    # In the repeated-owner test the four points are all on the
    # same side. Both signs of the cross alternative are needed.
    for mode,(no,_) in enumerate(roots("finish",X,"side")):
        ps = {(500,y,z) for y in (0,200) for z in (550,600)}
        assert first_face(no) == ({(x,z,y) for x,y,z in ps} if mode else ps)


def views():
    # Back-transform a whole problem with a single signed permutation.
    for _,f,_ in e.G:
        yield lambda p: points.view(f,p)


def check_poses(tests,expected):
    # The prescribed face is the anchor at +x. Each expected problem
    # must have an exclusion in which all the other inputs are known.
    for f,yes,no in expected:
        for tr in views():
            if tr(f)!=X:
                continue
            targets = {tr(p) for p in yes}
            allowed = {tr(p) for p in no}
            if any(req==targets and omit<=allowed for omit,req in tests):
                break
        else:
            raise ValueError((f,yes))


def isolated():
    # The one unused edge through the isolated corner of the central
    # configuration. It cannot also give an unaligned centre owner.
    A = e.star[7]|e.star[3]|{2,9}
    assert (e.star[4]-A)=={8}
    shifts = triple(4)
    w = (-500,-600,600)
    blocked = {O} | (shifts-{w}) | points.corner(5) | set().union(*(wings(i) for i in A))
    expected = []
    for k in e.I-A-{8}:
        for j in e.J:
            if j%2 or e.around[j].isdisjoint({k,8}):
                expected.append((F[j],{M[8],w,M[k]},blocked | (set(F)-{F[j]})))
    assert len(expected)==16
    check_poses(roots("isolated"),expected)


def rays():
    # Two other arrows point at 7 and 3 is covered. Check every
    # second midpoint and each of the six possible centre choices.
    expected = []
    base = points.corner(3) | (triple(7)-{W}) | wings(10) | wings(11)
    for k in e.I-e.star[7]:
        for j in e.J:
            blocked = base | (set(F)-{F[j]})
            if j in (1,3):
                for t in (150,200):
                    ps = {(600,t,z) if j==1 else (t,600,z) for z in (500,-500)}
                    expected.append((F[j],{E,W,M[k]},blocked | ps))
            else:
                expected.append((F[j],{E,W,M[k]},blocked))
    check_poses(roots("rays"),expected)
    for (no,yes),t in zip(roots("shiftedside",X,"forced-points"),(550,600),strict=True):
        assert yes=={W,E}
        allowed = (base | (set(M+F)-{E,X}) | points.corner(1) |
                   points.corner(5) | {(t,200,z) for z in (500,-500)})
        assert no<=allowed, no-allowed


def main():
    two_arrows()
    isolated()
    rays()
    print('PASS two-arrow hulls, both cycle signs, isolated and shifted incidences')


if __name__=='__main__':
    main()
