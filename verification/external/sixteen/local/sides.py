"""Point-by-point comparisons for the remaining single-face configurations."""
import ast
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE),str(HERE.parent/'side'),str(HERE.parent/'two')]
import lasttwo
import outgoing
import push
import enum3 as e
import points
from inputs import E, F, M, X, Z, roots, wings, ends
from arrows import first_face
from cycles import perpendicular, singles


def lerp(p,q,u):
    return tuple(((5-u)*a+u*b)//5 for a,b in zip(p,q))


def forbidden(row,owner,full=(),long=()):
    """Extend the assigned points only along segments of a single tile."""
    ps = points.owners(row)
    S,A,U,_,groups,_ = row
    G = dict(groups)
    assert set(full) | set(long) <= set(G)
    assert not set(full) & set(long)
    out = set().union(*(s for i,s in ps.items() if i!=owner))
    for i,f in [*U,(7,1),(10,1)]:
        if (i if i not in e.X else 'D')!=owner:
            out.update(lerp(F[f],M[i],u) for u in (1,4))
    for i in set(A)|G.keys():
        if owner==i:
            continue
        if i in full:
            out |= wings(i)
        if i in long:
            v = e.vtx(G[i])
            out.add(v)
            out.add(tuple(x or s*62//50 for x,s in zip(M[i],v)))
        for p in ps[i]:
            if max(map(abs,p))>600:
                out.add(tuple(x*660//abs(x) if abs(x)>600 else x for x in p))
    return out


def ordinary(row,owner,tr,full=(),long=()):
    known = forbidden(row,owner,full,long)
    assert tr(M[owner])==E and tr(F[dict(row[2])[owner]])==X
    return {tr(p) for p in known}


def far_rectangle(known):
    # Interpolate in just one rectangle of the opposite tile.
    assert {(x,y,-500) for x in (500,600) for y in (-200,200)}<=known
    known |= {(x,y,-500) for x in range(500,601,25) for y in range(-200,201,100)}


def usual(rows):
    a,b,c = roots('standard_side',X,'standard')
    for (no,_),swap in zip((a,b),(False,True)):
        assert first_face(no,swap)=={M[10]}
        assert (500,-500,200) not in no
    B = ends(7)-{(500,500,200)}
    J = (500,520,-500)
    assert len(B)==5
    for n in (0,1,2,5,6,7,8,9,14,16,17,18,21):
        row = rows[n]
        S,A,U,_,G,_ = row
        # Q has ordinary ends. Its far edge is 9. If 9 is grouped
        # this branch assumes its two full rectangles.
        full = [9] if 9 in dict(G) else []
        q = ordinary(row,8,lambda t:(t[2],-t[1],t[0]),full)
        assert set(S).isdisjoint(e.edges[8]) and 9 in set(A)|set(full)
        assert (600,200,-500) in q and 6 in A
        far_rectangle(q)
        assert roots("twoarrows",X,"forced-points")[1][0]-q=={(550,200,500)}
        known = ordinary(row,11,lambda p:(p[1],p[2],p[0]),full)
        far_rectangle(known)
        if n in (0,5):
            assert set(e.edges[11]) & set(S)=={6} and {6,9}<=set(A)
            assert roots("twoarrows",X,"forced-points")[2][0]-known=={
                (600,600,-500),(550,200,500)}
            continue
        assert 5 in A or dict(G)[5]==2
        assert (600,200,-500) in known and (600,600,500) in known
        R = (550,200,500)
        assert c[0]-(known|{(600,600,-500)})=={R}
        if (600,600,-500) in known:
            continue
        # The paired branch uses all five points of B, plus J
        # unless the centre is large enough for the cross implication.
        diffs = [no-known for no,_ in roots('standard_pair',X,'standard')]
        for section,v,extras in ((diffs[:1],600,[None]),(diffs[1:7],600,B|{J}),
                                  (diffs[7:13],550,B|{J}),(diffs[13:],550,B)):
            assert len(section)==len(extras)
            assert {frozenset(a) for a in section}=={
                frozenset({(v,200,500)}|({p} if p else set())) for p in extras}, (n,section)


def four_points(rows):
    for n in (3,4,12,13,6,7,16,21,10,11):
        r = rows[n]
        S,A,U,_,G,_ = r
        full = long = ()
        sign = 1
        if n in (3,4,12,13):
            tests = outgoing
            if 6 not in A:
                # Both-group obstruction. In (-z,y,-x), edge 6
                # is perpendicular at D and 1 is the in-face group.
                assert dict(G)=={1:0,6:2} and {0,3}<=set(A) and (5,4) in U and 3 not in S
                full = (6,)
        else:
            tests = push
            if n in (10,11):
                assert {6,11}<=set(A) and dict(G)[1]==2
                sign = -1
                long = (1,)
            else:
                assert {5,6}<=set(A) and dict(G)[9]==6
                long = (9,)
        known = ordinary(r,11 if sign>0 else 5,lambda p:(p[1],sign*p[2],p[0]),full,long)
        # The fixed point and the two-arrow .55 test.
        assert (600,200,-500) in known
        far_rectangle(known)
        forcing = (roots('twoarrows',X,'forced-points')[1] if tests is outgoing else
                   roots("standard_side",X,"standard")[2])
        assert forcing[0]-known=={(550,200,500)}
        hits = {(t,200,500) for t in (600,550)}
        for v,yes,no in tests.calls():
            assert set(yes)<=hits and set(no)-known=={(v,0,500)},(n,set(no)-known)
            hits.add((v,0,500))
        assert hits=={(x,y,500) for x in (550,600) for y in (0,200)}


def negative(rows):
    a,b,c = roots('negative',X,'side')
    extra = {(500,v,t) for v in (550,600) for t in (-200,0)}
    miss = extra | {(500,0,660)}
    assert first_face(a[0])==miss and first_face(b[0])=={(x,z,y) for x,y,z in miss}
    upper = ordinary(rows[11],8,lambda p:(p[2],-p[1],p[0]))
    # Here edge 9 is a single assignment with full rectangles.
    assert dict(rows[11][2])[9]==0
    upper |= {(z,-y,x) for x,y,z in wings(9)}
    assert c[0]-upper=={(600,0,500)}
    for n in (15,20):
        _,A,U,_,G,_ = rows[n]
        assert dict(G)[2]==0 and e.around[4]<=set(A)
        assert (8,2) in U and perpendicular(8,2)=={2,4} and 4 in A


def central(row):
    code = (HERE.parent/'side/central19.cpp').read_text()
    def read(name):
        data, = re.findall(r'\b'+name+r'=(\{[^;]*\});',code)
        return [tuple(p) for p in ast.literal_eval(data.replace('{','[').replace('}',']'))]
    assert set(read('must'))==points.owners(row)['centre'] & set([*F,(0,0,0)])
    assert set(read('omit'))<=forbidden(row,'centre')
    probes = read('tests')
    assert len(set(probes))==11 and 'omit.push_back(test);' in code
    _,A,U,_,G,_ = row
    assert (0,2) in U and perpendicular(0,2)=={2,4} and 4 in A and dict(G)[2]==4
    known = ordinary(row,8,lambda p:(p[2],-p[1],p[0]),long=[2])
    assert (600,200,-500) in known
    (no,yes), = roots('upper19',X,'side')
    assert yes=={(600,200,500)} and no-known=={(z,-y,x) for x,y,z in probes}


def neighbours():
    for n in (4,16):
        row = points.row_at(n)
        def tr(p):
            return (p[1],p[0],-p[2])
        known = {tr(p) for p in forbidden(row,5)}|{tr((520,0,-250))}
        probes = {(x,-520,0) for x in (100,200)}
        assert {tr(p) for p in points.owners(row)[5]} >= {X,F[5],M[10]}
        for x in (100,200):
            yes,no = lasttwo.qp(x)
            assert set(yes)=={F[5],M[10]} and set(no)-known=={(x,-520,0)}, (n,set(no)-known)
        known = {tr(p) for p in forbidden(row,9)} | probes
        assert tr(M[9])==M[0] and dict(row[2])[9]==0 and tr(F[0])==F[2]
        mark = (500,-600,-600)
        # In the plain branch the other alternative for the fixed
        # point is occupied by the rectangle on edge 3 in this view.
        assert (500,-600,-200) in known
        for mix in (False,True):
            yes,no = lasttwo.qprobe(mix)
            claim = mark if mix else (-500,-600,-200)
            assert tuple(yes)==lasttwo.canon((M[0],claim))
            assert set(no)<=set(lasttwo.canon(known|({mark} if not mix else set())))


def main():
    rows = singles()
    usual(rows)
    four_points(rows)
    negative(rows)
    central(rows[19])
    neighbours()
    print("PASS standard sides, outgoing and pushed points, negative, upper and last paired cases")


if __name__=='__main__':
    main()
