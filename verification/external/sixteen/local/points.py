"""Recover point lists from the *owners* in a row, in thousandths.

A successful geometric test can only use prescribed points from one tile
and forbidden points from other tiles. In particular a midpoint of two
points can be used only if those two points belong to the same tile.
"""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import ast

from enum3 import V, G, F, M, J, X, edges, vtx

ORIGIN = (0,0,0)


def row_at(i):
    line = (Path(__file__).resolve().parents[1] / "two/rows.txt").read_text().splitlines()[i]
    return ast.literal_eval("((" + line.split(" ((",1)[1])


def view(faces, p):
    # The signed images of the three positive basis vectors.
    return tuple(sum(p[j]*F[faces[2*j+1]][i] for j in range(3))//500 for i in range(3))


def corner(v):
    return {tuple(x if s>0 else -x for x,s in zip(point,vtx(v)))
            for point in product((500,600,775),repeat=3) if min(point)==500}


def wing(i, target=None):
    # The .68 transverse reach is for face-free directed tiles.
    # A group uses only the positive half towards its chosen endpoint.
    out = {M[i]}
    for j,x in enumerate(M[i]):
        if not x:
            continue
        sign = 1 if x > 0 else -1
        for y in (500,600,680 if target is None else 660):
            for z in (0,-200,200,-125,125,-50,50):
                if y>600 and z:
                    continue
                if target is not None and vtx(target)[M[i].index(0)]*z<0:
                    continue
                out.add(tuple(sign*y if k==j else t or z for k,t in enumerate(M[i])))
    return out


def hull(points):
    result = set(points)
    for k in range(2,len(points)+1):
        for subset in combinations(points,k):
            sums = [sum(row) for row in zip(*subset)]
            if all(x%k==0 for x in sums):
                result.add(tuple(x//k for x in sums))
    return result


@lru_cache(None)
def owners(row):
    available,arrows,singles,pairs,groups,j = row
    assert j==1
    known = {i:{p} for i,p in enumerate(M) if i not in X}
    known["D"] = hull([M[7],M[10],F[1]])
    remaining = J-{1}
    for i,f in singles:
        known[i] = hull([M[i],F[f]])
        remaining.remove(f)
    for i,f,g in pairs:
        known[i] = hull([M[i],F[f],F[g]])
        remaining -= {f,g}
    if remaining:
        assert len(remaining)==3 and len({f//2 for f in remaining})==3
        known["centre"] = hull([ORIGIN]+[F[f] for f in remaining])
    for v in V-set(available):
        known["corner"+str(v)] = corner(v)
    assert len(known)==16
    for i in arrows:
        known[i] |= wing(i)
        targets = (set(available)-{v for _,v in groups}) & set(edges[i])
        if len(targets)==1:
            v, = targets
            known[i].add(tuple(s*6//5 if x else s for x,s in zip(M[i],vtx(v))))
    for i,v in groups:
        known[i] |= wing(i,v)
        known[i] |= {p for p in corner(v) if sorted(map(abs,p))==[500,600,600]}
    return known


def check(row,owner,required,forbidden,extra=()):
    """Find an actual signed view for the *whole* input to one width call."""
    known = owners(row)
    yes = known[owner]
    no = set(extra).union(*(ps for k,ps in known.items() if k!=owner))
    hits = set(required)|{F[1]}
    assert len(hits)==len(required)+1 and len(forbidden)<=64
    errors = []
    for _,faces,_ in G:
        if hits <= {view(faces,p) for p in yes}:
            errors.append(set(forbidden)-{view(faces,p) for p in no})
            if not errors[-1]:
                return
    raise ValueError((row,owner,hits,min(errors,key=len) if errors else 'no signed view'))


def initial(row, index, data):
    owner = "D" if index==-1 else row[3][index][0]
    check(row,owner,*data)
    return data


def later(n, name, data):
    row = row_at(n)
    owner = "centre" if name=="central" else row[3][0][0]
    check(row,owner,*data)
    return data
