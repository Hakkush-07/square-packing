"""Search for separating combinations when two unit chords are missed."""
from itertools import product
from pathlib import Path
from textwrap import wrap

import numpy as np

from seventeen_transverse import angle_controls, cover


def controls(mode, j, sign):
    quad, quart = angle_controls()
    data = []
    for (A, B, P), (U, V, D, Q), (c, s, T, R) in product(quad, quart, quart):
        X = (s*A*Q, -A*c*U-B*R*V, -A*c*V+B*R*U)
        Y = (s*B*Q, -B*c*U+A*R*V, -B*c*V-A*R*U)
        W = P*Q*R
        m = (250*(U+V)*R-500*s*D)*P
        n = (250*(c*Q+s*(V if j == 1 else U))-500*T*(V if j == 1 else U))*P
        corners = []
        for a, y in product((0, 200), (0, 207)):
            u = -a if mode == 2 else a-100 if mode == 3 else a
            first = B*R*Q*u+A*R*Q*(50 if mode == 0 else 207-y)-m
            second = sign*(Y[j]*u-X[j]*y)-n if mode else first
            left = (900-2*a)*W-500*(X[0]-X[1]+X[2])
            right = (900-2*a)*W-500*(X[0]-X[1]-X[2])
            corners.append([first, second, left, right] if mode < 3 else [first, second, 0, 0])
        data.append(corners)
    return np.array(data, dtype=object).reshape(3, 5, 5, 4, -1)


def emit(index, case, path, box='root', name=''):
    """Limit peak kernel memory by joining small checked subtrees."""
    prefix = 'private ' if name else ''
    key = f'{index}{name}'
    statement = f'{prefix}theorem checked{key} : ∃ t, check {case} t\n    {box} :='
    if path.count('leaf') <= 16:
        data = '\n  '.join(wrap(path, 88, break_long_words=False))
        return f"""
private def tree{key} : Tree :=
  {data}

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
{statement}
  ⟨tree{key}, by decide +kernel⟩
"""
    _, axis, body = path.split(' ', 2)
    depth = 0
    for k, char in enumerate(body):
        depth += (char == '(') - (char == ')')
        if depth == 0:
            break
    left, right = body[:k+1], body[k+2:-1]
    parts = [int(i) for i in box.replace('⟨','').replace('⟩','').split(',')] if name else [0,128]*3
    start = int(axis)*2
    mid = sum(parts[start:start+2])//2

    def region(i):
        a,b,c,d,e,f = parts[:i]+[mid]+parts[i+1:]
        return f'⟨⟨{a},{b}⟩, ⟨{c},{d}⟩, ⟨{e},{f}⟩⟩'

    return (emit(index, case, left, region(start+1), name+'L') +
            emit(index, case, right, region(start), name+'R') + f"""
{statement}
  join {axis} checked{key}L checked{key}R
""")


def main():
    header = '''module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Test

/-! # Checked combinations for the paired chords

Regenerate with verification/seventeen_face.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.FaceTest
open Transverse

set_option Elab.async false
set_option maxRecDepth 10000

private theorem join {d : Branch} {q : Box} (i : TwentyTwo.Axis)
    (l : ∃ t, check d t (q.cut i false)) (r : ∃ t, check d t (q.cut i true)) :
    ∃ t, check d t q := by
  obtain ⟨a, ha⟩ := l
  obtain ⟨b, hb⟩ := r
  exact ⟨.split i a b, by simp only [check,ha,hb,Bool.and_self]⟩
'''
    cases = [(0, 1, 1)] + list(product((1, 2, 3), (1, 2), (1, -1)))
    for index, (mode, j, sign) in enumerate(cases):
        path = cover(controls(mode, j, sign))
        print(index, mode, j, sign, path.count('leaf'), flush=True)
        case = f'⟨{mode == 0}, {mode == 2}, {mode == 3}, {j == 1}, {sign == 1}⟩'.lower()
        header += emit(index, case, path)
    target = Path('SquarePacking/CubePacking/Seventeen/FaceTest/Verified.lean')
    target.write_text(header+'\nend SquarePacking.CubePacking.Seventeen.FaceTest\n')


if __name__ == '__main__':
    main()
