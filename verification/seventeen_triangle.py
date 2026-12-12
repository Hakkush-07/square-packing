"""Generate the untrusted splitting and weight choices for the patch triangle.

Run from the repository root. Triangle.Test checks every integer comparison
and the coverage of the tree in Lean, independently of this generator.
"""
from pathlib import Path
from textwrap import wrap

S = 65536
ROOT = ((0, S), (-S, S), (-S, S))
WEIGHTS = ((4, 3, 4), (4, 1, 9), (4, 2, 2), (4, 1, 3), (4, 1, 4),
           (4, 1, 5), (4, 3, 3), (4, 1, 2), (4, 2, 3), (1, 1, 1))
VERTICES = ((740, 740), (740, 770), (786, 1000), (990, 1000), (995, 995))


def small(lo, hi):
    return max(0, lo, -hi)


def mag(lo, hi):
    return max(-lo, hi)


def data(w):
    for x, y in VERTICES:
        a = (x*w[0], (x-1000)*w[1], (x-1550)*w[2])
        b = ((y-1000)*w[0], y*w[1], (y-1550)*w[2])
        cross = tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
        yield a, b, cross, sum(v*v for v in a+b)


TESTS = [(w, sum(w), tuple(data(w))) for w in WEIGHTS]


def dot(q, v):
    pairs = [(k*a, k*b) for (a, b), k in zip(q, v)]
    return sum(map(min, pairs)), sum(map(max, pairs))


def check(q):
    lower = sum(small(*e)**2 for e in q)
    if lower > S**2 or sum(mag(*e)**2 for e in q) < S**2:
        return '-'
    floor = max(2*S**2, 2*S*sum(small(*e) for e in q) + S**2 - lower)
    for i, (w, total, tests) in enumerate(TESTS):
        gap = 2*S**3*total - (4*S**2-floor)*mag(*dot(q, w))
        if gap < 0:
            continue
        for a, b, cross, z in tests:
            upper = (z*S**2 - small(*dot(q, a))**2 - small(*dot(q, b))**2
                     + 2*S*mag(*dot(q, cross)))
            if 4*S**4*upper > 1000000*gap**2:
                break
        else:
            return 'abcdefghij'[i]


def split(box, axis):
    k = 'xyz'.index(axis)
    a, b = box[k]
    m = (a+b)//2
    assert a < m < b
    for ends in ((a, m), (m, b)):
        yield box[:k]+(ends,)+box[k+1:]


def tree(box):
    leaf = check(box)
    if leaf:
        return leaf
    k = max(range(3), key=lambda j: box[j][1]-box[j][0])
    axis = 'xyz'[k]
    return axis + ''.join(tree(child) for child in split(box, axis))


def main():
    header = '''module

public import SquarePacking.CubePacking.Seventeen.Patch.Triangle.Test

/-! # A kernel-checked cover for the patch triangle

Regenerate with verification/seventeen_triangle.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Triangle

set_option maxRecDepth 10000
'''
    blocks = []

    def emit(box, path):
        if len(path) > 131:
            left, right = split(box, path[0])
            cut = 1
            pending = 1
            while pending:
                pending += 1 if path[cut] in 'xyz' else -1
                cut += 1
            return f"(.split _ '{path[0]}' {emit(left, path[1:cut])} {emit(right, path[cut:])})"
        key = 'box' + str(len(blocks))
        coords = ', '.join(f'⟨{a}, {b}⟩' for a, b in box)
        lines = ('\\\n      ').join(wrap(path, 62, break_on_hyphens=False))
        blocks.append(f"""
set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem {key} : Covered ⟨{coords}⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "{lines}".toList) (by decide +kernel)
""")
        return key

    trace = tree(ROOT)
    result = emit(ROOT, trace)
    result = '\n    '.join(wrap(result, 90))
    path = Path('SquarePacking/CubePacking/Seventeen/Patch/Triangle/Verified.lean')
    path.write_text(header + ''.join(blocks) + f"""
set_option maxHeartbeats 4000000 in
-- Combine the checked subtrees into a single cover.
theorem covered : Covered root :=
    {result}

end SquarePacking.CubePacking.Seventeen.Patch.Triangle
""")
    print(f"{(len(trace)+1)//2} leaves in {len(blocks)} blocks")


if __name__ == '__main__':
    main()
