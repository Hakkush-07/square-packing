"""Check the two-column reset in Appendix A of Covering a square with unit squares.

The scale, width and vertical advance are rational. For the second tilt we
enclose q = sqrt(2z + z²) between consecutive rational grid points. Tests
on the two endpoints use g = 1 + z after eliminating q².
"""

from fractions import Fraction as Q
from math import ceil, floor, isqrt


def below(W, z, intercept, slope):
    """Area below a sloping cut between x = 0 and x = W + z y."""
    width = W + z * intercept
    assert z * slope < 1
    return (W * intercept + z * intercept ** 2 / 2
            + slope * width ** 2 / (2 * (1 - z * slope)))


def check_scale(a):
    N = a * a
    r = Q(40, a)
    R = N + Q(1, 2) - r
    z = 1 / R
    W, D = N - 1 - r, N + 1 - r
    g = 1 + z
    q2 = 2 * z + z * z
    assert g * g == 1 + q2 and z * R == 1
    # Precision 1/N² keeps the uncertainty in each triangular area bounded.
    den = N ** 2
    lo = Q(isqrt(floor(q2 * den ** 2)), den)
    hi = lo + Q(1, den)
    assert 0 < lo ** 2 <= q2 < hi ** 2
    assert 20 * (hi + z) <= r <= Q(1, 4)

    # Both sides of the integer-width boundary, including equality.
    for extra in (0, z, Q(1, 2), 1 - z * z / 3, 1, 1 + z * z / 3):
        w = W + extra
        b = ceil(w - W)
        s = R * (W - w + b)
        assert extra ** 2 <= 1 + z * z and 0 <= b <= 2 and 0 <= s < R
        assert w + z * s - b == W

    # For fixed intercept, the area below a cut increases with its slope.
    A_lo = below(W, z, D, lo) - below(W, z, 0, hi + z)
    A_hi = below(W, z, D, hi) - below(W, z, 0, lo + z)
    pair_lo = 2 * R * (W + 1 - z * (hi + z))
    pair_hi = 2 * R * (W + 1 - z * (lo + z))
    assert 0 < A_lo <= A_hi <= N ** 2
    assert 0 < pair_lo - A_hi <= pair_hi - A_lo <= N * (N + 1)
    assert 2 * N ** 2 + N - pair_lo <= 5 * r * N

    for q in (lo, hi):
        p = q + z
        F = N - r - 2 * p
        advance = D + F + 2 * p
        assert advance == 2 * R and W + z * advance - 2 == W
        assert W + z * (D + F) <= (N + 3) * (1 - z * p)
        assert D > z * (N + 3) and D + F + p * (N + 3) < 4 * R
        # Compare subtraction of two cuts to integration in the shear y - px.
        pair = below(W, z, D + F, p) - below(W, z, 0, p)
        assert pair == 2 * R * (W + 1 - z * p)
        assert pair_lo <= pair <= pair_hi

        # Lower piece, then upper piece. The inequalities are affine in q
        # after using p² = 2z(1+p) and the displayed upper bound on x.
        assert D + z <= N * g and F + z * (N + 3) <= N * g
        for i in (0, 1, N // 2, N - 2, N - 1):
            reach = W - i + p * ((i + 1) * g - z) + 2 * z * (1 + p) * (N - i + 1)
            assert reach < g * (N - i + i * q)
            right = N - r + z * i + 3 * z + 2 * q
            assert g * right + q <= g * i + N + 1 - i
        for j in (0, 1, N // 2, N - 2):
            count = N - 1 - j
            bottom = (j + 1) * g - z + p * (W - j - 1)
            assert D + q * (W - j + 2) - bottom <= count - 3 * z
            assert (count - 3 * z) ** 2 * (1 + z * z) <= (count - z) ** 2
            assert F + p * (j + 1) - ((j + 1) * g + q * j) <= count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the arithmetic checks are enabled.")
    scales = (160, 161, 200, 257, 1000, 10**4, 10**6, 10**10, 10**14)
    for scale in scales:
        check_scale(scale)
    print(f"Three orientations: {len(scales)} scales, six initial widths per scale, "
          "pair areas and two-column resets.")
