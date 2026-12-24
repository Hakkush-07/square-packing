"""Exact spot checks for the blocks in Sections 3 and 4 of Square packing just below an integer.

Run with python3 -IBu blocks.py. Only the standard library is used.
These checks sample individual signed blocks with a straight continuation
below the start at zero and positive slack. They do not certify the asymptotic argument.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, floor


def separated(first, second):
    """Use normals to the four edge directions of the two unit squares."""
    for square in (first, second):
        for edge in (1, 3):
            dx, dy = (square[edge][i] - square[0][i] for i in range(2))
            left = [x * dx + y * dy for x, y in first]
            right = [x * dx + y * dy for x, y in second]
            if max(left) <= min(right) or max(right) <= min(left):
                return True
    return False


def check_block(t, z, M, B, P, slack_fraction):
    """Use a rational half-angle tangent t. All coordinates are rational."""
    a, u = (1 - t*t) / (1 + t*t), 2*t / (1 + t*t)
    T, lam = u / a, 1 / a
    d, q = 1 + z*T, 1 - a
    Z = q*d / (z*lam)
    kappa = q*q*d / z
    c = abs(T) + lam - 1 + kappa
    v0 = max(0, -u)
    w = d*v0 + max(0, u - z*a)
    s = F(4)
    eta = slack_fraction*q*d
    chi = (M*a + B*q)*d + w + eta - z*s
    J = P / Z
    truncated = J <= M - B
    tiles = []

    def right(y):
        rise = max(y - B, 0)
        if truncated:
            rise = min(rise, J)
        return s - T*y + P + c + kappa*rise

    def add(x, y, cosine, sine):
        assert cosine**2 + sine**2 == 1
        square = ((x, y), (x + cosine, y + sine),
                  (x + cosine - sine, y + sine + cosine), (x - sine, y + cosine))
        for X, Y in square:
            assert 0 <= Y <= chi + z*X
            assert s - T*Y <= X <= right(Y)
        # Check any intersection of an edge with a break in the boundary.
        levels = (B, B + J) if truncated else (B,)
        for (x0, y0), (x1, y1) in zip(square, square[1:] + square[:1]):
            for h in levels:
                if min(y0, y1) < h < max(y0, y1):
                    assert x0 + (x1 - x0)*(h - y0)/(y1 - y0) <= right(h)
        for other in tiles:
            # Every point is at most sqrt(2) from the first vertex.
            if abs(other[0][0] - x) < 3 and abs(other[0][1] - y) < 3:
                assert separated(other, square)
        tiles.append(square)

    for i in range(P):
        start = min(M, B + floor(i / Z))
        for j in range(M - start):
            y = start + v0 + j*a
            add(s + i*lam - y*T, y, a, u)
    for j in range(M):
        skipped = min(P, ceil(max(0, j + 1 - B)*Z))
        for i in range(P - skipped):
            add(s + skipped*lam - j*T + max(-T, 0) + i, F(j), F(1), F(0))
    assert len(tiles) == P*M

    # Compute polygon area independently by the shoelace formula.
    left_y = (chi + z*s)/d
    end_t = T if truncated else T - kappa
    end_s = s + P*lam + c if truncated else s + P + c - kappa*B
    end_d = 1 + end_t*z
    right_y = (chi + end_s*z)/end_d
    assert min(left_y, right_y) >= B
    polygon = [(s, 0), (s + P + c, 0), (right(B), B)]
    if truncated:
        assert right_y >= B + J
        polygon.append((right(B + J), B + J))
    polygon.extend([(right(right_y), right_y), (s - T*left_y, left_y)])
    assert right_y == chi + z*right(right_y)
    area = sum(x*v - y*u for (x, y), (u, v)
               in zip(polygon, polygon[1:] + polygon[:1])) / 2
    offset = w + eta
    if truncated:
        predicted = (M*a + B*q + q*J)*c + (P*lam + c)*offset/d + z*c*c/(2*d)
    else:
        err = chi + end_s*z - M*end_d
        predicted = M*c + (M - B)*q*offset/z + err**2/(2*z*end_d) - offset**2/(2*z*d)
    assert area - M*P == predicted
    return ('positive' if t > 0 else 'negative',
            'truncated' if truncated else 'straight exit'), len(tiles)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active.")
    blocks, counts = Counter(), Counter()
    angles = [F(1, 7), -F(1, 7), F(1, 12), -F(1, 12)]
    slopes = [F(1, 30), F(1, 50)]
    for args in product(angles, slopes, [5, 8], [0, 2, 4], [2, 6, 10], [F(0), F(1, 2)]):
        key, count = check_block(*args)
        blocks[key] += 1
        counts[key] += count
    for key in sorted(blocks):
        print(*key, blocks[key], "blocks,", counts[key], "tiles")
    assert (sum(blocks.values()), sum(counts.values())) == (288, 11232)
    print("Passed all 288 blocks with 11,232 tiles.")


if __name__ == "__main__":
    main()
