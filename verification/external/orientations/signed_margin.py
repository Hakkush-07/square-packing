"""Exact spot checks of the strict signed tile estimate in Tilt scales and one extra square.

Run with Python 3.10 or later. This integrates a piecewise linear profile on
clipped polygons, independently of the overlap and hole decomposition.
"""

from fractions import Fraction as Q
from math import floor


def clip(poly, axis, level, lower):
    """Clip a counterclockwise polygon by one closed half-plane."""
    if not poly:
        return []
    result = []
    a = poly[-1]
    for b in poly:
        before = a[axis] >= level if lower else a[axis] <= level
        after = b[axis] >= level if lower else b[axis] <= level
        if before != after:
            t = (level - a[axis]) / (b[axis] - a[axis])
            result.append(tuple(u + t * (v - u) for u, v in zip(a, b)))
        if after:
            result.append(b)
        a = b
    return result


def pieces(poly, axis, eps):
    """Yield pieces on which the coordinate is retained and p(z) = m*z + d."""
    lo = min(v[axis] for v in poly)
    hi = max(v[axis] for v in poly)
    for i in range(floor(lo), floor(hi) + 1):
        # The profile is zero up to .12 from an integer, one from .20.
        corners = [(eps, 0), (Q(3, 25), 0), (Q(1, 5), 1),
                   (Q(4, 5), 1), (Q(22, 25), 0), (Q(1), 0)]
        for (a, pa), (b, pb) in zip(corners, corners[1:]):
            if i + b <= lo or i + a >= hi:
                continue
            part = clip(clip(poly, axis, i + a, True), axis, i + b, False)
            if len(part) >= 3:
                slope = (pb - pa) / (b - a)
                yield part, slope, pa - slope * (i + a)


def moments(poly):
    """Area and integrals of x and y from oriented triangles at the origin."""
    area = mx = my = Q(0)
    for (x, y), (u, v) in zip(poly, poly[1:] + poly[:1]):
        twice = x * v - y * u
        area += twice
        mx += twice * (x + u)
        my += twice * (y + v)
    return area / 2, mx / 6, my / 6


def raw_mass(eps, c, s, tx, ty):
    # (tx, ty) is the center minus (1/2, 1/2).
    tile = [(tx + (1 + i*c - j*s)/2, ty + (1 + i*s + j*c)/2)
            for i, j in [(-1, -1), (1, -1), (1, 1), (-1, 1)]]
    total = Q(0)
    for vertical, a, d in pieces(tile, 0, eps):
        for region, b, f in pieces(vertical, 1, eps):
            area, mx, my = moments(region)
            total += area + 100*eps*(a*mx + b*my + (d+f)*area)
    return total


def run():
    count = 0
    for eps in [Q(1, 200), Q(1, 1000), Q(1, 10000)]:
        # The mean of p is 17/25 and the excluded interval has p = 0.
        normalizer = (1-eps)**2 + 200*eps*(1-eps)*Q(17, 25)
        if raw_mass(eps, Q(1), Q(0), -eps/2, Q(1, 5)) != normalizer:
            raise ArithmeticError("Upright normalization failed")
        for q in [200, 331, 1000, 10000]:
            # alpha = 2 arctan(1/q), so 0 < alpha < 1/100.
            c, s = Q(q*q-1, q*q+1), Q(2*q, q*q+1)
            a = (c+s-1)/2
            near = {Q(0), eps/2, eps, -a, a, eps-a, eps+a, Q(1, 10)}
            for tx in sorted(near):
                for ty in [Q(1, 20), -Q(1, 10), Q(3, 25), Q(1, 5), Q(1, 2)]:
                    for sign in [-1, 1]:
                        value = raw_mass(eps, c, sign*s, tx, ty)
                        # Compare with the stronger coefficient from the section proof.
                        bound = normalizer + 17*eps*(1/c-1)
                        if value < bound:
                            raise ArithmeticError((eps, c, sign*s, tx, ty, value, bound))
                        count += 1
    print(f"Passed {count} strict margin checks and 3 upright normalizations.")


if __name__ == "__main__":
    run()
