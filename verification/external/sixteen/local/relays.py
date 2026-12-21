"""Check the single-face and grouped transfers against the solver inputs."""
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from inputs import E, F, M, W, X, Y, Z, check, roots, points, triple, wings


def relay(t):
    return {(600,t,z) for z in (-500,500)}


def single():
    other = {M[i] for i in (3,4,10)}
    base = other | set(F[2:])
    shifts = relay(600)
    off = base | shifts
    check(roots('offface'),[(off,set())]+[(off|{p},set()) for p in
          product((500,600),(500,600),(-200,200))])
    # For the plain tests reflection gives the negative height
    # whenever the seed of the implication has positive height.
    plain = [(base-{M[4]},set()),(other|shifts|relay(200),set())]
    tips = [(500,600,200,100),(500,600,100,0),(500,500,200,0),
            (600,500,200,0),(600,600,200,0)]
    for x,y,z,t in tips:
        plain.append((other|shifts|relay(t)|{(x,y,z)},set()))
    check(roots('face16'),plain)
    check(roots('plain66',X,'grouped'),[(other|shifts|relay(0)|{(500,660,0)},set())])
    # With W present there must be a missing mark of the triple.
    # The two orthogonal projections are no longer interchangeable.
    misses = triple(7)-{W}
    wing = {(x,y,z) for x,y,z in wings(7) if abs(z)==200}
    assert len(wing)==6
    check(roots('large',X,'forced-points'),
          [(base|{p,q},set()) for p,q in product(wing,misses)])
    wing |= {(500,600,t) for t in (-100,0,100)}
    check(roots('mixed',X,'forced-points'),[
        (base|{p,q}|relay(100 if p[1]==600 and abs(p[2])==200 else 0),set())
        for p,q in product(wing,misses)])
    check(roots('mixed66',X,'grouped'),
          [(base|relay(0)|{p,(500,660,0)},set()) for p in misses])


def groups():
    check(roots('reach',E,'forced-points'),[
        ((set(M)-{E})|{X,Y,(680,500,0),p,q},set())
        for p,q in product(triple(7)-{W},triple(3))])
    # Each orientation of the single group gets all five possible
    # extra face centres. T already occupies the first outward tip.
    d1 = roots('d1',E,'forced-points')
    assert len(d1)==10
    for j,(no,_) in enumerate(d1):
        s = 1 if j<5 else -1
        known = (set(M)-{M[10]}) | {X,(600,200,500),(600,s*200,500)}
        known |= wings(3) | wings(4) | points.corner(5 if s>0 else 7)
        assert {(y,s*z,x) for x,y,z in no} <= known
    patch = {X,Y,Z,M[10],M[11],(500,660,0)}
    check(roots('hpatch',E,'grouped'),[(patch,set())]+[(patch|{p},set())
        for p in product((500,775),repeat=3) if min(p)<max(p)])
    # In the four-arrow case miss one of the negative tips up to
    # symmetry, then one element of each of the two possible hulls.
    forbidden = {(x,y,z) for x,y,z in wings(10)|wings(11) if x==200 or y==200}
    a = {(1005,500,500),(1005,500,520),(600,500,640)}
    b = {(y,x,z) for x,y,z in a}
    check(roots('asym',E,'grouped'),[(forbidden|{p,q,r},set())
        for p,q,r in product(a,b,[(500,500,-200),(500,600,-200)])])


def both():
    # The in-face group at K reaches its positive wing. Convexity
    # with the midpoint gives the small sloping segment. For the
    # .15 point first interpolate from -.2 to -.6 at x=.6.
    g = points.hull([*triple(5),M[10],(600,-200,500)])
    g |= {(500+x,-2*x,500) for x in range(101)}
    assert (600,-600,500) in g and (600,-200,500) in g
    g.add((550,-150,500))
    common = (set(M+F)-{X,E}) | g | points.wing(3) | points.wing(4)
    extra = ((500,100,500),(700,500,-500),None,(500,600,200))
    for (no,_),p in zip(roots("both",X,"grouped"),extra,strict=True):
        v = 7 if p is None else 3
        z = 500 if v==7 else -500
        h = points.hull([*triple(v),(620,500,z),(600,500,z),(500,500,z)])
        assert no-(common|points.corner(10-v)|h) == ({p} if p else set())


def main():
    single()
    groups()
    both()
    print("PASS fixed-point relays, reach, grouped patches and both-group inputs")


if __name__=='__main__':
    main()
