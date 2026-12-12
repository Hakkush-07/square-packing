"""Generate short-segment certificates with the split-corner search utilities."""
from itertools import product
from pathlib import Path
from textwrap import wrap

import numpy as np

from seventeen_transverse import cover, rotations


def controls(i, ex, ey):
    cells = []
    for X, Y, Z, W, _, _, _ in rotations():
        corners = []
        for u, y in product((115, 250), (170, 200)):
            z = 1480-3*y
            face = 10*(X[0]*u+Y[0]*y-250*W)+Z[0]*z
            endpoint = 10*(ex*X[i]*u+ey*Y[i]*(300-y)-250*W)+Z[i]*(930+z)
            left = (1000-2*u)*W-500*(X[0]-X[1]+X[2])
            right = (1000-2*u)*W-500*(X[0]-X[1]-X[2])
            vals = [endpoint, face, left, right]
            corners.append(vals)
        cells.append(corners)
    return np.array(cells, dtype=object).reshape(3, 5, 3, 4, -1)


def main():
    header = '''module

public import SquarePacking.CubePacking.Seventeen.EdgeSegments.Test

/-! # Kernel checks for the short segments

Regenerate with verification/seventeen_segments.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.EdgeSegments
open Transverse

set_option maxRecDepth 10000
'''
    for index, (i, ex, ey) in enumerate(((1, -1, 1), (1, -1, -1), (2, 1, -1), (2, -1, -1))):
        path = cover(controls(i, ex, ey))
        path = '\n  '.join(wrap(path, 88, break_long_words=False))
        print(index, path.count('leaf'), flush=True)
        case = f'⟨{i}, {ex > 0}, {ey > 0}⟩'.lower()
        header += f"""
private def tree{index} : Tree :=
  {path}

set_option maxHeartbeats 12000000 in
-- Check every integer coefficient on each cell in this branch.
theorem checked{index} : ∃ t, check {case} t root :=
  ⟨tree{index}, by decide +kernel⟩
"""
    p = Path('SquarePacking/CubePacking/Seventeen/EdgeSegments/Verified.lean')
    p.write_text(header+'\nend SquarePacking.CubePacking.Seventeen.EdgeSegments\n')


if __name__ == '__main__':
    main()
