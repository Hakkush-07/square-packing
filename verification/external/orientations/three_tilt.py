"""Exact examples of the explicit three-orientation bound on fifth powers.

The width, the sheared coordinates and the squared second tangent are
rational. Only the two side counts need square roots. No tiles are sampled
in the representative end. Test each column and each row at its extremes.
"""

from fractions import Fraction as F
from math import ceil, floor, isqrt
from pathlib import Path


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def floor_difference(a, b):
    """Compute floor(a - sqrt(b)) exactly, allowing equality at an integer."""
    m = floor(a) - isqrt(floor(b))
    return m if (a - m)**2 >= b else m - 1


def example(t):
    """Return one row of the comparison table for integer t at least 12."""
    require(t >= 12, "The construction starts at 12^5")
    k = t**5
    b, M = ceil(F(2*t**3, 3)), ceil(F(2*t**2, 3))
    R = b - F(1, 10)
    gamma = (R**2 - 1) / (R**2 + 1)
    z = 2*R / (R**2 - 1)
    w = (b + z)*gamma
    length = k - b + w
    r = M - 2 - F(226, 100*t)
    require(0 < w < b and M-3 <= r and r + z*w <= M, "Strip dimensions")
    count = (k-b)**2
    for S, side in ((k, length), (k-b, k-b)):
        n = S - 2*(M-1)
        require(n > 0 and 2*r + z*w + n/gamma <= side, "Strip length")
        count += b*n

    q = (2 + F(471, 100*t) + F(36, 10*t*t)) / M
    a = 1-q
    pitch = 1/a
    p2 = pitch**2 - 1
    slope = q*q/z
    require(0 < p2 < slope**2, "Positive slopes on both sides")
    require(r >= M*a and (r - M*a)**2 >= p2, "Common intercept")
    require(z*t**3 <= F(3001, 1000) and p2*t*t <= F(11, 4)**2, "Two tangent bounds")
    c = slope + pitch - 1
    P = floor(w - slope*M - c)
    f = w - slope*M - c - P
    require(P > 0 and 0 <= f < 1, "End width")

    # In coordinates (x - p(M-y), y), a tilted column spans one pitch.
    # For each column test the lower and upper cuts and the roof.
    starts = []
    for i in range(P):
        J = floor(i*pitch*z/q)
        starts.append(J)
        if J < M:
            require(J*q <= i*pitch*z, "Column under the roof")
            require((i+1)*pitch <= P + c + slope*J, "Right edge of column")
    main = sum(max(M-J, 0) for J in starts)
    sides = 0
    active = 0
    for j in range(M):
        while active < P and starts[active] <= j:
            active += 1
        if active < P:
            first = active + c + slope*j
            require(first >= active*pitch, "Row clear of tilted columns")
            require(r + z*first >= j+1, "Row under the roof")
            require(first + P-active == P+c+slope*j, "Row against the right cut")
            main += P-active
        i = M-j-1
        if i >= 3:
            left = isqrt(floor(p2*i*i))
            right = floor_difference(f+slope*i, p2*i*i)
            require(left >= 0 and right >= 0 and j+1 <= r, "Side rows")
            sides += left+right
    require(main == M*P, "End count")
    deficit = k*k - (count + 4*(main+sides))
    bound = min(20*t*t, F(381, 25)*t*t + 54*t)
    require(0 < deficit <= bound, "Total deletion bound")
    print(f"k={k:,}, b={b}, M={M}, P={P}, deletions={deficit:,}, "
          f"uniform bound={floor(bound):,}")
    return k, deficit, floor(bound)


if __name__ == "__main__":
    rows = [example(root) for root in (12, 13, 16, 20, 21)]
    readme = Path(__file__).with_name("README.md").read_text(encoding="utf-8")
    table = readme.split("| Grid side $k$ | Deletions in the construction |", 1)[1]
    lines = table.split("\n\n", 1)[0].splitlines()[2:]
    expected = [tuple(int(cell.replace(",", "")) for cell in line.strip("|").split("|"))
                for line in lines]
    require(rows == expected, "The three-orientation table differs from the exact counts")
