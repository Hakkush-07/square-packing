"""Propose integer coefficients and subdivisions for the oblique patch test.

Lean independently checks the pairs of polynomial identities, as well
as every subdivision and every nonnegative coefficient test. Run from the
repository root with Python 3.10+.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from textwrap import wrap

DEG = (4, 8, 2)
KEYS = list(product(*(range(d+1) for d in DEG)))
ROOT = Path('SquarePacking/CubePacking/Seventeen/Patch/Oblique')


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
        return '![' + ','.join(str(t[i, j, k]) for k in range(3)) + ']'
    def row(i):
        return '![' + ',\n     '.join(', '.join(triple(i, j) for j in range(m, m+3))
                                      for m in range(0, 9, 3)) + ']'
    return '![' + ',\n   '.join(map(row, range(5))) + ']'


def emit(name, e, f):
    p, q = coeffs(e, -1), coeffs(e, 1)
    tree = cover(p, q)
    print(name, tree.count('leaf'), flush=True)
    code = '''module

public import SquarePacking.CubePacking.Seventeen.Patch.Oblique.Forms

/-! # Coefficients and bisections for the oblique estimate

Regenerate with verification/seventeen_oblique.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

set_option maxRecDepth 10000
'''
    for key, t, sign in [('lower', p, '(-1)'), ('upper', q, '1')]:
        code += f"""
private def {key} : Table :=
  {table(t)}

set_option maxHeartbeats 12000000 in
-- Expand the 135 Bernstein basis functions and check the polynomial identity.
private theorem {key}_eq (x y z : ℝ) : eval {key} x y z = {f} {sign} x y z := by
  norm_num [eval, Fin.sum_univ_succ, basis, {key}, {f.split()[0]}, cosine, sine, denom]
  ring
"""
    path = '\n  '.join(wrap(tree, 85, break_long_words=False))
    code += f"""
private def subdivision : Tree :=
  {path}

set_option maxHeartbeats 12000000 in
-- Check all coefficient inequalities by kernel reduction.
private theorem checked : Safe lower upper :=
  subdivision.sound (by decide +kernel)

theorem {name.lower()} (x y z : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ {f} (-1) x y z ∨ 0 ≤ {f} 1 x y z := by
  simpa only [lower_eq, upper_eq] using checked x hx y hy z hz

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
"""
    if abs(e) == 2:
        code = code.replace('Oblique.Forms', 'Oblique.Extra')
    (ROOT/(name+'.lean')).write_text(code)


if __name__ == '__main__':
    emit('Positive', 1, 'forward true')
    emit('Negative', -1, 'forward false')
    emit('Ordered', 0, 'backward')
    emit('Plus', 2, 'extra 1')
    emit('Minus', -2, 'extra (-1)')
