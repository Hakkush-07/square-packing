"""Generate short-segment certificates with the split-corner search utilities."""
from itertools import product
from pathlib import Path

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
    cases = [(1, -1, 1), (1, -1, -1), (2, 1, -1), (2, -1, -1)]
    lines = []
    for index, case in enumerate(cases):
        row = cover(controls(*case))
        print(index, case, row.count('.'), flush=True)
        lines.append(row)
    target = Path('verification/external/side-three-covers/segments.txt')
    target.write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    main()
