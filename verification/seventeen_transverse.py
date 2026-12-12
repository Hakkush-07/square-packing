"""Propose a separating combination for each small orientation cell.

Run from the repository root with NumPy and SciPy. Floating point linear
programming is only a search heuristic. The generated Lean module checks
every separating inequality using integer arithmetic.
"""
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path
from textwrap import wrap

import numpy as np
from scipy.optimize import linprog


def angle_controls():
    # Quadratic and quartic control points for the full half-angle intervals.
    q = [(1, 0, 1), (2, 2, 2), (0, 2, 2)]
    v = [tuple(map(sum, zip(*[(x*t, y*t, x*b, w*t)
          for j, (x, y, w) in enumerate(q) for h, (_, b, t) in enumerate(q)
          if j+h == n]))) for n in range(5)]
    return q, v


def rotations():
    q, v = angle_controls()
    for (A, B, P), (U, V, T, Q), (c, s, R) in product(q, v, q):
        X = (s*A*Q, -A*c*U-B*V*R, -A*c*V+B*U*R)
        Y = (s*B*Q, -B*c*U+A*V*R, -B*c*V-A*U*R)
        Z = (c*P*Q, s*U*P, s*V*P)
        W = P*Q*R
        yield X, Y, Z, W, A*R*Q, B*R*Q, 250*(U+V)*P*R-500*s*T*P


def controls(i, e, k, branch):
    cells = []
    for X, Y, Z, W, across, along, gap in rotations():
        corners = []
        for u, y, z in product((115, 250), (170, 200), (0, 97)):
            first = (290-y)*across if branch != 2 else 0
            second = u*along if branch != 1 else 0
            sign = 1 if i == 0 else (-1 if i == 1 else -e)
            face = sign*(X[i]*u+e*Y[i]*y)+Z[i]*z-250*W
            left = (1000-2*u)*W-500*(X[0]-X[1]+X[2])
            right = (1000-2*u)*W-500*(X[0]-X[1]-X[2])
            vals = [first+second-gap, face, left, right]
            if k:
                j = abs(k)-1
                vals.append((1 if k > 0 else -1)*(X[j]*(u-50)+e*Y[j]*(y-250))
                            + Z[j]*(300-z)-250*W)
            corners.append(vals)
        cells.append(corners)
    return np.array(cells, dtype=object).reshape(3, 5, 3, 8, -1)


def children(m, axis):
    # All entries of a control point can be multiplied by the same positive
    # factor. Normalize by binomial factors before applying de Casteljau.
    chunk = np.moveaxis(m, axis, 0)
    factors = (2, 1, 2) if len(chunk) == 3 else (12, 3, 2, 3, 12)
    a = [v*f for v, f in zip(chunk, factors)]
    l, r = [], []
    for n in range(len(a)):
        l.append(a[0])
        r.append(a[-1])
        a = [x+y for x, y in zip(a, a[1:])]
    # Convert the actual coefficients to the basis without binomial factors.
    for group in (l, r):
        for n in range(len(group)):
            group[n] = group[n]*(2**(len(group)-1-n))*(factors[0]//factors[n])
    return [np.moveaxis(np.array(u, dtype=object), 0, axis) for u in (l, r[::-1])]


def mix(m):
    a = m.reshape(-1, m.shape[-1])
    n = a.shape[1]
    if any(all(x > 0 for x in row) for row in a):
        return
    b = np.array(a, dtype=float)
    b /= np.maximum(np.max(abs(b), axis=1), 1)[:, None]
    strict = [1, 1, 0, 0]+([1] if n == 5 else [])
    res = linprog([0]*n+[-1], A_ub=np.c_[b, np.ones(len(a))], b_ub=np.zeros(len(a)),
                  A_eq=[strict+[0]], b_eq=[1], bounds=[(0, 100)]*n+[(0, 1)])
    if not res.success:
        return
    for den in (5, 20, 100, 500, 5000, 100000, 10**9):
        r = [Fraction(float(c)).limit_denominator(den) for c in res.x[:-1]]
        common = lcm(*(f.denominator for f in r))
        vals = [int(f*common) for f in r]
        if sum(x*y for x, y in zip(vals, strict)) and np.max(a@np.array(vals,dtype=object)) <= 0:
            vals += [0]*(5-len(vals))
            return '(.leaf ⟨'+', '.join(map(str, vals))+'⟩)'


def cover(m, depths=(0, 0, 0)):
    leaf = mix(m)
    if leaf:
        return leaf
    assert max(depths) < 7, depths
    i = min(range(3), key=lambda j: depths[j])
    depths = tuple(d+(j == i) for j, d in enumerate(depths))
    l, r = (cover(z, depths) for z in children(m, i))
    return f'(.split {i} {l} {r})'


def mode(i, e, k, branch):
    return ('⟨' + ', '.join(map(str, (e > 0, branch != 1, branch != 2,
            i, i == 0 or (i == 2 and e == -1), max(0, abs(k)-1), k > 0, k != 0))) + '⟩').lower()


def main():
    header = '''module

public import SquarePacking.CubePacking.Seventeen.Transverse.Test

/-! # Separating combinations for the split-corner test

Regenerate with verification/seventeen_transverse.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.Transverse

set_option maxRecDepth 10000
'''
    data = [(i, e, 0, b) for e, b in [(1, 0), (-1, 1), (-1, 2)] for i in [1, 2]]
    data += [(0, 1, k, 0) for k in (1, -1, 2, -2, 3, -3)]
    for index, case in enumerate(data):
        path = cover(controls(*case))
        path = '\n  '.join(wrap(path, 88, break_long_words=False))
        print(index, case, path.count('leaf'), flush=True)
        header += f"""
private def tree{index} : Tree :=
  {path}

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked{index} : ∃ t : Tree, t.check {mode(*case)} root :=
  ⟨tree{index}, by decide +kernel⟩
"""
    target = Path('SquarePacking/CubePacking/Seventeen/Transverse/Verified.lean')
    target.write_text(header+'\nend SquarePacking.CubePacking.Seventeen.Transverse\n')


if __name__ == '__main__':
    main()
