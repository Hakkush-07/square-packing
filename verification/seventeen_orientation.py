"""Suggest bisections for the remaining light-mark orientation range.

Run from the repository root with python3 verification/seventeen_orientation.py.
Floating point is used only for choosing a tree. Lean checks every terminal
box with rational arithmetic and verifies coverage of the full parameter cube.
"""

from math import isqrt
from pathlib import Path
from textwrap import wrap

S = 65536
ROOT = (0, S, 0, S, 0, S)
AXES = (0, 2, 4)


def score(box):
    b0, b1, c0, c1, h0, h1 = box
    a0 = isqrt(S * S - b1 * b1)
    a1 = isqrt(S * S - b0 * b0) + 1
    s0 = isqrt(S * S - c1 * c1)
    s1 = isqrt(S * S - c0 * c0) + 1
    rem = isqrt(max(0, S**4 - (a1 * s1) ** 2)) / S**2
    bl, bh, _, ch, hl, hh = (n / S for n in box)
    al, ah, sl, sh = (n / S for n in (a0, a1, s0, s1))
    x, X, y, Y = al * sl, ah * sh, bl * sl, bh * sh
    d = min(0.5, 1 - (x + max(rem, bl * (1.414 - 0.415 * hh**2) - ah * ch * hh)) / 2)
    if d < 0.2:
        return -1
    f = min((1.414 - 0.415 * h**2 - sh * (1 - h**2)) / 2 for h in (hl, hh))

    def branch(same):
        need = f - (bh * (d - 0.1) if same else -bl * 0.1)
        if need > 0.23 * ah:
            return 0.23 * ah - need
        cap = 0.6 - need / ah
        face = 0.5 - X * d - Y * cap - 0.13 * ch
        if x >= 0.96 and cap <= 0.46:
            face = 1
        rest = ((1 - x*x) * d*d + (1 - y*y) * cap**2 + 0.13**2
                + 0.26 * ch * (X*d + Y*cap)
                + (-2*x*y*0.2*0.37 if same else 2*X*Y*d*cap))
        return max(-face, rest - 0.25)

    return max(branch(True), branch(False))


def split(box, i):
    left, right = list(box), list(box)
    left[i+1] = right[i] = (box[i] + box[i+1]) // 2
    return tuple(left), tuple(right)


def choose(box):
    def loss(i):
        a, b = map(score, split(box, i))
        return (max(0, a) + max(0, b) + 0.03 * ((a > 0) + (b > 0))
                - 0.0001 * (box[i+1] - box[i]) / S)
    return min((i for i in AXES if box[i+1] - box[i] > 1), key=loss)


def tree(box):
    if score(box) < -1e-11:
        return '.'
    i = choose(box)
    return 'bch'[i // 2] + ''.join(tree(child) for child in split(box, i))


def main():
    header = '''module

public import SquarePacking.CubePacking.Seventeen.Orientation.Test

/-! # A checked subdivision of the orientation parameters

Regenerate the bisections with verification/seventeen_orientation.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.Orientation

set_option maxRecDepth 10000
'''
    blocks = []

    def emit(box):
        path = tree(box)
        if len(path) > 175:
            i = 2 * 'bch'.index(path[0])
            left, right = (emit(child) for child in split(box, i))
            return f"(.split _ '{path[0]}' {left} {right})"
        key = 'box' + str(len(blocks))
        coords = ', '.join(map(str, box))
        lines = ('\\\n      ').join(wrap(path, 62))
        blocks.append(f"""
set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem {key} : Covered ⟨{coords}⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "{lines}".toList) (by decide +kernel)
""")
        return key

    result = emit(ROOT)
    result = '\n    '.join(wrap(result, 90))
    path = Path('SquarePacking/CubePacking/Seventeen/Orientation/Verified.lean')
    path.write_text(header + ''.join(blocks) + f"""
theorem covered : Covered root :=
    {result}

end SquarePacking.CubePacking.Seventeen.Orientation
""")
    print(f"{tree(ROOT).count('.')} leaves in {len(blocks)} blocks")


if __name__ == '__main__':
    main()
