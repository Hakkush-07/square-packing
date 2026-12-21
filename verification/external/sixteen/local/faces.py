"""Audit the face alternatives and the arguments of the local width calls.

Coordinates are in thousandths. The audit is independent of the search
outcomes. It does not infer a point from an unresolved call.
"""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE),str(HERE.parent/"two")]

import common0
import common8
import enum3 as e
import fourshort
import off
import points
import reach
import twocentres as pairs


def calls(module):
    """Capture precisely the inputs that main passes to the width program."""
    args = []
    with patch.object(module,"check_width",lambda _,d,x,y: args.append((x,y)) or ()), \
            redirect_stdout(StringIO()):
        module.main(None)
    return args


def wrong_face(j,S,A,free):
    assert 7 not in S
    v,i,k = (3,5,3) if j==3 else (5,8,4)
    if v not in S and (i in A or 11 in A):
        return
    assert {i,11,k} <= set(A) and set(e.edges[k]) & free == {v}


def side_calls():
    # Return the forbidden points to the original coordinates. This
    # fixes a single view for both the hits and all the misses.
    arguments = calls(off)
    assert len(arguments)==5
    for n,(j,(yes,no)) in enumerate(zip((0,2,3,3,3),arguments)):
        def back(p):
            x,y,z = p
            return {0:(-x,y,z), 2:(y,-x,z), 3:(y,x,z)}[j]

        hits = {back(p) for p in [e.F[1],*yes]}
        assert hits=={e.F[j],e.M[7],e.M[10]}
        allowed = set(e.F+e.M)-hits
        if n>=2:
            allowed |= points.corner(7)
            for i in ((5,),(11,),(3,5,11))[n-2]:
                allowed |= {p for p in points.wing(i) if max(map(abs,p))<=600}
            if n==4:
                allowed.add((600,500,-600))
            else:
                allowed |= points.corner(3)
        assert len(no)<=64 and set(map(back,no))<=allowed


def rows():
    count = Counter()
    for key,group in e.opts():
        for row in group:
            S,A,U,P,G,j = row
            free = set(S)-{v for _,v in G}
            if j<0:
                count["empty"]+=1
                assert not ({3,7}<=free or {5,7}<=free)
                # Two half rectangles towards 7. An arrow on 11 must
                # use 6 if 7 is already claimed by the repeated tile.
                if 7 in free and (6 in S or 11 not in A):
                    assert 6 in S and {6,9,11}<=set(A) and (5,3) in U and (8,5) in U
                    assert {2,3}.isdisjoint(S)
                    count["half"]+=1
            if j in (3,5):
                wrong_face(j,S,A,free)
                count["side"]+=1
            if j==1:
                assert set(S)&e.face[1]=={1} and {3,4}<=set(A)
                count["common"]+=1
                if P:
                    for i in range(-1,len(P)):
                        for variant in range(3):
                            points.initial(row,i,pairs.approx(row,i,variant))
                    count["paired"]+=1
    assert count==dict(empty=1482,half=8,side=529,common=194,paired=172)
    print("PASS face alternatives",dict(count))


def paired():
    args = calls(common8)
    probes = [(500,-200,z) for z in (0,100,150,200,250)]
    assert len(args)==6
    for n in (0,1,2,9,10,11,12,13):
        row = points.row_at(n)
        points.check(row,"D",*args[0],extra=probes)
        for probe,data in zip(probes,args[1:]):
            points.check(row,8,*data,extra=[probe])
    edge_zero, = calls(common0)
    points.check(points.row_at(5),0,*edge_zero,extra=[(-196,-500,-500)])
    target = [(520,0,-250)]
    for n in (3,4,7,8,15,16,17,18):
        points.check(points.row_at(n),"D",reach.inside,reach.outside,extra=target)
    for n in (7,8,17,18):
        def swap(ps):
            return [(y,x,z) for x,y,z in ps]
        points.check(points.row_at(n),0,swap(fourshort.inside),swap(fourshort.outside),extra=target)
    print("PASS paired owner, edge 8, edge 0 and short-reach inputs")


if __name__ == "__main__":
    side_calls()
    rows()
    paired()
