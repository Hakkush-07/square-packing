"""Search for separating combinations when two unit chords are missed."""
from itertools import product
from pathlib import Path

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


def main():
    cases = [(0, 1, 1)] + list(product((1, 2, 3), (1, 2), (1, -1)))
    lines = []
    for index, case in enumerate(cases):
        row = cover(controls(*case))
        print(index, case, row.count('.'), flush=True)
        lines.append(row)
    target = Path('verification/external/side-three-covers/face.txt')
    target.write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    main()
