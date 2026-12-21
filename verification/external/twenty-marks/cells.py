"""Axial tests on the seven coordinate classes in Twenty.Profiles.

The input is a multiset. Within each coordinate class the necessary tests
are rounded outwards. They include both orderings of the biased slab.
"""
from functools import lru_cache
from itertools import product, permutations, combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import axes

if not __debug__:
    raise SystemExit("Enable Python assertions")

def plane(x, y):
    return (x >= 2 and y >= 2,
            x >= 2 and (abs(y) < 2 or x > 2 and y == -2),
            -2 < x <= 2 and -2 < y <= 2,
            abs(x) <= 2 and -2 < y <= 2 and (x != -2 or y == 2) and (x != 2 or y != 2),
            abs(x) < 2 or 0 < y < 2,
            abs(x) <= 2 and abs(y) <= 2 and (abs(x) != 2 or x*y <= 0)
            and (abs(y) != 2 or x*y >= 0))


def component(p, f):
    return p[abs(f)-1] * (1 if f > 0 else -1)


def masks(d):
    """For each mark, a bit per signed projection, test and slab."""
    points = tuple(product(range(-3,4), repeat=d))
    tests = set()
    for order in permutations(range(1,d+1)):
        for signs in product((1,-1), repeat=d):
            view = [a*b for a,b in zip(order, signs)]
            for n in range(6):
                for slab in range(2 if d == 3 else 1):
                    row = []
                    for p in points:
                        x,y,*z = [component(p,f) for f in view]
                        if plane(x,y)[n] and (not z or (z[0] >= 2 if slab == 0 else -2 < z[0] <= 2)):
                            row.append(p)
                    tests.add(frozenset(row))
    # Hitting each inclusion-minimal row is equivalent to hitting all.
    rows = sorted((a for a in tests if not any(b < a for b in tests)),
                  key=lambda a: (len(a),sorted(a)))
    return (1 << len(rows))-1, {p:sum(1 << i for i,r in enumerate(rows) if p in r) for p in points}


def fit(target, sites):
    """Assign one coordinate class per site, permitting repeated marks."""
    # Rows common to all choices at a site are already covered.
    available = 0
    for opts in sites:
        forced = target
        for mask in opts:
            available |= mask
            forced &= mask
        target &= ~forced
    if target & ~available:
        return False
    sites = [sorted({mask & target for mask in opts} - {0}) for opts in sites]
    sites = [opts for opts in sites if opts]
    @lru_cache(None)
    def possible(left, free):
        if not left:
            return True
        # Select an unhit test. Some unused site must pay for it.
        bit = left & -left
        for i, opts in enumerate(sites):
            if free >> i & 1:
                for t in opts:
                    if t & bit and possible(left & ~t, free ^ (1 << i)):
                        return True
        return False
    return possible(target,(1 << len(sites))-1)


def labels(p):
    out = frozenset(f for f in axes.faces if component(p,f) >= 2)
    strict = frozenset(f for f in out if component(p,f) > 2)
    return out,strict


def check_roles(p):
    out,strict = labels(p)
    # Missing edge {f,g} at vertex v. Its two tests require a strict
    # f and a strict g, each with the remaining coordinate exactly 2.
    for v in axes.vertices:
        for f,g,k in permutations(v):
            x,y,z = (component(p,i) for i in (f,g,k))
            if plane(x,-z)[1] and y >= 2:
                assert out == {f,g} or (out == v and strict in ({f},{f,g}))
            # Empty face f. Order the edges fg (eligible) and fk (strict).
            if plane(x,-z)[1] and -2 < y <= 2:
                assert (out == {f} or (out == v and strict == {f}) or
                        (out == {f,g} and g not in strict) or
                        (out == {f,k} and strict == {f}))


def finish(A, counts, holes, roles):
    sites = []
    for f in A:
        sites.append(classes[frozenset([f])])
    for v in axes.vertices:
        # With just one corner mark each, any missing edge forces W.
        sites.append([(p,m) for p,m in classes[v]
                      if all(labels(p)[1] == e for e in holes if e <= v)])
    for e,n in counts.items():
        if n == 1:
            # A doubly strict point is ineligible on either face.
            sites.append([(p,m) for p,m in classes[e]
                          if labels(p)[1] in (e, set() if roles[e] == axes.SHARED else {roles[e]})])
        elif n > 1:
            sites.extend([classes[e]]*n)
    assert len(sites) == 19 and all(sites)
    if len(A) == 2:
        # Normalize the two signed faces to x-, y-. Lean supplies the escape.
        for site in sites:
            for p,_ in site:
                x,y = (component(p,-f) for f in A)
                if max(map(abs,p)) <= 2:
                    assert y == -2 or (x == -2 and y < 2) or x == y == 2
        return
    # Include every one-face survivor, even if some edge labels are
    # unrealizable. Branch on all six planar tests in every signed view.
    assert len(A) == 1
    assert not fit(target, [sorted({m for _,m in site}) for site in sites])


def compare_lean():
    # The 12 entries in each row use exactly the order in Export.lean.
    rows = sys.stdin.read().splitlines()
    assert len(rows)==343
    for (x,y,z),actual in zip(product(range(-3,4),repeat=3),rows):
        bits = [b and slab for b in plane(x,y) for slab in (z>=2,-2<z<=2)]
        assert actual=="".join(str(int(b)) for b in bits),(x,y,z,actual)
    print("PASS 4116 Lean slab incidences")


if __name__ == "__main__":
    if sys.argv[1:]==["--compare"]:
        compare_lean()
        raise SystemExit
    board, xy = masks(2)
    assert not fit(board, [sorted(set(xy.values()))]*6)
    print("PASS six marks cannot hit the planar tests")
    target, xyz = masks(3)
    classes = {}
    for p,m in xyz.items():
        check_roles(p)
        classes.setdefault(labels(p)[0],[]).append((p,m))
    # A missing edge needs W or both U labels. For three missing edges
    # this still costs at least three marks, counted at this vertex only.
    for v in axes.vertices:
        for k in range(4):
            for holes in combinations(axes.star[v],k):
                for count in range(4):
                    for U in combinations(v,count):
                        assert count + sum(not e <= set(U) for e in holes) >= k
    total = axes.exhaust(finish)
    assert (total["after slabs"],total["labels, A=1"],total["labels, A=2"]) == (81144,744,252)
    print("PASS 343 cells, 81144 layouts, 744 one-face exclusions, 252 two-face reductions")
