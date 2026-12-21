"""Check the physical joins and all choices of successors in the curve proof."""
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

sys.path.insert(0, str(HERE.parent/'grouped'))
import enum3 as e
import groups
import points
from inputs import M, F, roots, triple, X, E


def singles():
    return [r for (_,b,k,_), rows in e.opts() if b and not k for r in rows if r[-1]==1]


def perpendicular(i,f):
    return e.around[f]-{i,e.opposite[i,f]}


def minus(p,q):
    return tuple(x-y for x,y in zip(p,q))


def times(a,p):
    return tuple(a*x//500 for x in p)


def add(*ps):
    return tuple(map(sum, zip(*ps)))


def send(i,f,j,d):
    """P(d) on edge j, displaced outwards from f."""
    assert j in perpendicular(i,f)
    return add(M[j],times(100,F[f]),times(d,minus(M[i],F[f])))


def frame(i,f,j):
    x,y,z = F[f],minus(M[i],F[f]),minus(M[j],F[f])
    assert {x.index(next(t for t in x if t)) for x in (x,y,z)} == {0,1,2}
    # Coefficient vectors of the two curves, including the face translation.
    outgoing = M[j],times(-1000,z),times(-510,x)
    incoming = M[i],times(-1000,x),times(-510,y)
    return outgoing,incoming


def receivers(U,i):
    for j in perpendicular(i,U[i]):
        if j in U:
            assert U[j] != U[i]
            # In the receiver's coordinates the missed point is
            # (.5,.6,+/-d). Hence d=.2 forces .1 and d<=.1 forces 0.
            for d in (0,100,200):
                dx = F[U[j]]
                dy = minus(M[j],dx)
                dz = minus(M[i],F[U[i]])
                assert dy==F[U[i]] and all(x*z==y*z==0 for x,y,z in zip(dx,dy,dz))
                assert send(i,U[i],j,d)==add(dx,times(600,dy),times(d,dz))
            yield j


def check_cycles(row, domain=None, repeated=False):
    """An outgoing zero forces another zero. A nonparticipant misses
    P(0), so the .66 fixed-point rule gives its transverse reach."""
    _,A,singles,_,groups0,*_ = row
    U,G = dict(singles),dict(groups0)
    L = set(U) if domain is None else set(domain)
    incident = {i:set(receivers(U,i)) for i in L}
    for i in L:
        assert incident[i]<=L
        for j in perpendicular(i,U[i])-incident[i]:
            if j in e.X and repeated:
                # Only this direction on D is certified by negative.cpp.
                assert send(i,U[i],j,0)==(500,0,600)
            else:
                assert j in A or j in G
                assert send(i,U[i],j,0) in points.wing(j,G.get(j))
    # Choose one recipient per passing edge. It suffices to consider
    # partial maps whose image is contained in their domain.
    count = 0
    for chosen in product(*([None,*incident[i]] for i in sorted(L))):
        succ = {i:j for i,j in zip(sorted(L),chosen) if j is not None}
        if not succ or not set(succ.values())<=succ.keys():
            continue
        assert len(set(succ.values()))==len(succ) and set(succ.values())==succ.keys()
        count += 1
        for i,j in succ.items():
            assert i!=j
            assert frame(i,U[i],j)[0] == frame(j,U[j],succ[j])[1]
            far, = perpendicular(i,U[i])-{j}
            assert far not in succ
            tip = add(M[far],times(160,F[U[i]]))
            if far in U:
                assert tip == add(F[U[far]],times(660,minus(M[far],F[U[far]])))
            elif repeated and far in e.X:
                assert tip==(500,0,660)
            else:
                assert far in A or far in G
                assert add(M[far],times(180 if far in A else 160,F[U[i]])) in points.wing(far,G.get(far))
    return count


def pair_ends():
    for n in (3,15):
        row = points.row_at(n)
        S,A,U,_,G,_ = row
        assert set(e.edges[8]).isdisjoint(S)
        assert check_cycles(row,repeated=True)==1
        for i,j,d in ((8,2,200),(2,9,100),(9,8,0)):
            assert set(receivers(dict(U),i))=={j}
            far, = perpendicular(i,dict(U)[i])-{j}
            assert far in A or far in dict(G)
            wing = points.wing(far,dict(G).get(far))
            assert send(i,dict(U)[i],far,d) in (wing | {
                e.mean((a,b)) for a,b in product(wing,repeat=2) if all(
                    (x+y)%2==0 for x,y in zip(a,b))})
    S,A,U,_,G,_ = points.row_at(14)
    assert not (set(e.edges[1]) & (set(S)-set(dict(G).values())))
    for j in perpendicular(1,dict(U)[1]):
        assert j in A or j in dict(G)
        assert send(1,dict(U)[1],j,200) in points.wing(j,dict(G).get(j))


def negative(rows):
    for n,full in ((10,8),(11,9)):
        row = rows[n]
        S,A,singles,_,G,_ = row
        U = dict(singles)
        assert dict(G)=={1:2} and perpendicular(0,U[0]) == {1,3} and 3 in A
        # On y- in row 11 edge 2 can also pass to 0. Both exits
        # from 0 are blocked, so 0 cannot pass a zero and reaches .66.
        assert check_cycles(row,{0,2,8,9},True)==1
        # No zero is possible. The non-arrow receiver of the .1
        # point would have to pass a zero, so full has both rectangles.
        assert set(receivers(U,full)) == {2}
        assert perpendicular(full,U[full]) - {2} <= set(A)
        if n==10:
            assert perpendicular(9,U[9]) == {full,11} and 11 in A
        else:
            assert not set(e.edges[8]) & set(S)
            assert send(8,U[8],10,0) == (500,0,600)


def shape_inputs():
    # In every cycle frame the opposite midpoint belongs elsewhere.
    # The forward one is on the next tile, the far one reaches .66.
    common = {M[3],M[4],M[10],(500,600,0),(660,0,-500),*F[2:]}
    assert E not in common and X not in common
    assert {a for a,_ in roots('shapeFar',X,'grouped')} == {
        frozenset(common|{p}) for p in triple(7)}


def main():
    zero = count = states = 0
    for a,h in product(range(2),range(4)):
        for row in sorted(set(groups.cases(a,0,h))):
            count += 1
            states += check_cycles(row)
            if h:
                groups.nozero(row)
            else:
                zero += 1
                # When no assignments can pass P(0), P(.1) also
                # has no recipient. All wings would then be full.
                assert row[2] and not row[3] and not row[4]
    assert count==zero+70 and zero>0
    print("PASS", count,"single-face layouts,",states,"nonempty closed successor maps")
    pair_ends()
    negative(singles())
    shape_inputs()
    print("PASS paired, negative-side and far-edge cycle checks")


if __name__=='__main__':
    main()
