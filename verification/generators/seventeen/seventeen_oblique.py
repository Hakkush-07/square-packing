"""Propose integer coefficients and subdivisions for the oblique patch test.

The external Lean runner checks the resulting data by exact integer arithmetic.
The geometric proof only uses a successful result of that check.
Run from the repository root with Python 3.10+.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from textwrap import wrap

DEG = (4, 8, 2)
KEYS = list(product(*(range(d+1) for d in DEG)))
ROOT = Path('SquarePacking/CubePacking/SideThree/Patch/Oblique')


def circle(x):
    return 1-x*x, 2*x, 1+x*x


def form(e, j, a, b, g):
    A, B, P = circle(a if e else a*b)
    U, V, Q = circle(b)
    c, s, R = circle(g)
    if abs(e) == 2:
        i = e//2
        w = A*s*Q + i*(A*c*U-B*V*R) + A*c*V + B*U*R
        z = B*s*Q + B*c*U + A*V*R + j*(B*c*V-A*U*R)
        return (50*(U+V)*P**2*Q*R - 20*B*P*Q**2*R - 50*A*(2*P*Q*R-z)*Q
                - 83*s*U*V*P**2 + P*Q*(8*P*Q*R-5*w))
    if not e:
        return (40*((U+V)*P-(A+B)*Q)*P*Q*R + 40*A*B*s*Q**2 - 31*s*U*V*P**2
                + (20*(1+j)*B*Q-11*U*P)*(A*c*V-B*U*R))
    L, M = B*c*U+e*A*V*R, B*c*V-e*A*U*R
    w = B*s*Q + (L+j*M if e == 1 else j*L+M)
    h = e*A*c*V+B*U*R
    return 20*(U+V)*P**2*Q*R - 31*s*U*V*P**2 - 11*U*h*P - 20*A*(2*P*Q*R-w)*Q


def lagrange(d, j):
    # Interpolation at 0, ..., d in the unnormalised Bernstein basis.
    p = [F(1)]
    for i in range(d+1):
        if i == j:
            continue
        p = [(u*(-i) + v*(1-i))/(j-i) for u, v in zip(p+[F()], [F()]+p)]
    return p


def transform(p, axis, rows):
    return {key: sum(c*p[key[:axis]+(j,)+key[axis+1:]]
                     for j, c in enumerate(rows[key[axis]]) if c) for key in KEYS}


def coeffs(e, sign):
    t = {key: form(e, sign, *key) for key in KEYS}
    for axis, d in enumerate(DEG):
        t = transform(t, axis, list(zip(*(lagrange(d, i) for i in range(d+1)))))
    assert all(c.denominator == 1 for c in t.values())
    return {key: int(c) for key, c in t.items()}


def child(t, axis, right):
    d = DEG[axis]
    rows = [[comb(j, i)*2**i if right else comb(d-j, d-i)*2**(d-i)
             for j in range(d+1)] for i in range(d+1)]
    return transform(t, axis, rows)


def mixture(p, q):
    lo, hi = F(), F(1)
    for k in KEYS:
        a, b = p[k], q[k]
        if a < 0 and b < 0:
            return None
        if a < 0:
            lo = max(lo, F(-a, b-a))
        if b < 0:
            hi = min(hi, F(a, a-b))
    if lo <= hi:
        return f'(.leaf {lo.denominator-lo.numerator} {lo.numerator})'


def cover(p, q, depths=(0, 0, 0)):
    proof = mixture(p, q)
    if proof:
        return proof
    assert sum(depths) < 40
    kids = [[(child(p, i, r), child(q, i, r)) for r in (False, True)] for i in range(3)]
    axis = max(range(3), key=lambda i: (
        sum(bool(mixture(*pair)) for pair in kids[i]), -depths[i]))
    depths = tuple(v+(i == axis) for i, v in enumerate(depths))
    l, r = (cover(a, b, depths) for a, b in kids[axis])
    return f"(.split .{'xyz'[axis]} {l} {r})"


def table(t):
    def triple(i, j):
        return '#v[' + ','.join(str(t[i, j, k]) for k in range(3)) + ']'
    def row(i):
        return '#v[' + ',\n     '.join(', '.join(triple(i, j) for j in range(m, m+3))
                                      for m in range(0, 9, 3)) + ']'
    return '#v[' + ',\n   '.join(map(row, range(5))) + ']'


def emit(name, e):
    p, q = coeffs(e, -1), coeffs(e, 1)
    tree = cover(p, q)
    print(name, tree.count('leaf'), flush=True)
    path = '\n    '.join(wrap(tree, 85, break_long_words=False))
    code = f"""module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Arithmetic

/-! # Oblique patch data for the {name.lower()} case

Regenerate with verification/generators/seventeen/seventeen_oblique.py.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

def {name.lower()}Input : Input where
  lower := tableOfVector
    {table(p)}
  upper := tableOfVector
    {table(q)}
  subdivision :=
    {path}

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
"""
    (ROOT/(name+'.lean')).write_text(code)


if __name__ == '__main__':
    emit('Positive', 1)
    emit('Negative', -1)
    emit('Ordered', 0)
    emit('Plus', 2)
    emit('Minus', -2)
