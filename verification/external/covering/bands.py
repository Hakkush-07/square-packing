"""Independent arithmetic checks for the bounded-saving argument."""

from fractions import Fraction as F
from math import isqrt


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def wall(m: int, reciprocal: int | None = None) -> int:
    """Enclose irrational shortenings by consecutive multiples of 1/unit."""
    cutoff = 1 if reciprocal is None else (reciprocal - 1).bit_length()
    if reciprocal is not None:
        require(2 <= reciprocal <= 2**m, "angle cutoff outside the wall schedule")
    unit = 1 << (6 * m + 72)
    eps = unit >> m
    steps = 0
    delay_lo = delay_hi = 0
    for i in range(m, 0, -1):
        width = unit >> i
        lo = hi = width
        rows = 0
        first = max(i, cutoff)
        for j in range(first, m + 1):
            sine = unit >> j
            require(width % sine == 0, "incomplete subdivision")
            if reciprocal is not None:
                require(sine * reciprocal <= unit, "forbidden sine in wall schedule")
            root = isqrt(unit**2 - sine**2)
            b_lo, b_hi = unit - root - 1, unit - root
            require(b_lo > 0, "insufficient precision")
            q = lo // b_hi
            require(q == hi // b_lo, f"ambiguous floor at {m=}, {i=}, {j=}")
            require(q <= (2 << (2 * first - i) if j == first else 8), "too many steps in one batch")
            lo -= q * b_hi
            hi -= q * b_lo
            rows += q
        require(0 <= lo <= hi and hi * unit <= eps**2, "bad final delay")
        require(rows * unit >= width - lo, "negative advance")
        steps += rows
        delay_lo += lo
        delay_hi += hi
    extra = 0 if reciprocal is None else 8 * reciprocal**2
    require(steps <= (20 << m) + extra, "wall is too deep")
    # T_i = width - delay_i. Bound the tail height and mass separately.
    initial = F(eps, 10 * unit)
    z_hi = initial + steps - F(unit - eps - delay_hi, unit) + F(1, 2)
    mass_lo = steps - F(unit - eps - delay_lo, 2 * unit)
    if reciprocal is None:
        require(z_hi <= (22 << m), "tail starts too late")
    else:
        depth = 100 * reciprocal**2
        require((32 << m) <= depth < (64 << m), "wrong depth scale")
        require(z_hi <= depth, "restricted tail starts too late")
    require(z_hi - mass_lo <= F(eps, unit), "excessive wall loss")
    return steps


def eta(x: F) -> F:
    """Normalized integral of the polynomial cutoff on [1,2]."""
    u = min(F(1), max(F(0), x - 1))
    return u**3 * (10 - 15 * u + 6 * u**2)


def partition(depth: int) -> int:
    # Normalize the smallest scale to one. Include all transition endpoints.
    scales = [F(512**j) for j in range(depth, -1, -1)]
    height = 8 * scales[0]
    points = {F(0), height / 2}
    for r in scales:
        points.update(r * x for x in [1, F(5, 4), F(3, 2), F(7, 4), 2, 3])
    points |= {height - y for y in points}
    for y in points:
        terms = [eta(y / scales[0]) + eta((height - y) / scales[0]) - 1]
        for r in scales[1:]:
            require(1025 * r <= height, "band crosses a wall")
            for z in (y, height - y):
                terms.append(eta(z / r) - eta(z / (512 * r)))
        residual = 1 - sum(terms)
        require(min(terms) >= 0 and 0 <= residual <= 1, "negative partition term")
        require(residual == 2 - eta(y) - eta(height - y), "partition identity")
        require(not residual or min(y, height - y) < 2, "residual outside end strips")
    return len(points)


def antiderivative(t: F) -> F:
    """Integral from zero to t of the negative fractional part."""
    n = t // 1
    return -F(n, 2) - (t - n) ** 2 / 2


def phase(slope: F) -> int:
    """Compare direct chords with the averaged primitive at exact atoms."""
    s = 2 * slope / (1 + slope**2)
    c = (1 - slope**2) / (1 + slope**2)
    b = 1 - c
    require(s**2 + c**2 == 1 and 0 < s <= F(1, 2), "invalid tilt")
    atoms = [(F(0), F(4, 5)), (F(93, 100), F(11, 100)),
             (F(3, 100), F(1, 5)), (F(2, 5), F(3, 2))]
    mass = sum(weight for _, weight in atoms)

    def mean(t: F) -> F:
        return sum(weight * (antiderivative(t + b - x) - antiderivative(t - x))
                   for x, weight in atoms) / b

    def chord(offset: F) -> F:
        return max(F(0), min(s, (c + s) / 2 - abs(offset))) / (c * s)

    shifts = {F(j, 37) for j in range(-37, 38)}
    for x, _ in atoms:
        shifts.update(x - offset for offset in (0, b, s, b + s))
    for t in shifts:
        a = t - (c - s) / 2
        total = F(0)
        for x, weight in atoms:
            v = (x - a) % 1
            total += weight * (chord(v) + chord(v - 1))
        expected = mass - b * (mean(t + s) - mean(t)) / (c * s)
        require(total == expected, f"incorrect phase at {slope=}, {t=}")
    return len(shifts)


def offsets(q: int) -> int:
    """Compare actual certificate costs with the lower bound at the chosen side."""
    samples = {F(0), F(1, q**2), F(1, q), F(2, q), F(1, 4), F(1, 2)}
    for alpha in samples:
        if alpha * q < 1:
            k = q // 2
            # Restrict the integer lines to the smaller board.
            side = k - alpha
            mass = (k - 1) * side / (1 - F(1, q))
        else:
            k = alpha * q**2 // 4
            side = k - alpha
            density = 1 / (alpha - F(1, q**2))
            mass = (k - 1) * alpha * side * density
            require(side**2 - mass >= side / 4, "insufficient strip saving")
        require(side**2 - mass >= (q + alpha * q**2) / 64, "offset bound")
    return len(samples)


def restricted() -> None:
    cutoffs = [2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65, 1024, 2**24 + 1]
    for q in cutoffs:
        wall((100 * q**2 // 32).bit_length() - 1, q)
    print(f"{len(cutoffs)} restricted wall schedules passed")
    print(f"{sum(offsets(q) for q in cutoffs if q >= 16)} offset examples passed")
    for t in [4, 7, 16, 101, 1024, 10**8]:
        q, alpha = t**2, F(1, t)
        side = t**3 // 4 - alpha
        gap = q + alpha * side
        require(side / 4 >= F(t, 40) * gap, "short-board ratio")
    print("6 short-board obstructions passed")


def main() -> None:
    levels = [*range(25), 32, 48, 64, 96, 128]
    counts = [wall(m) for m in levels]
    print(f"{len(counts)} wall schedules passed, including m={levels[-1]}")
    print(f"{sum(partition(j) for j in range(10))} band partition checks passed")
    print(f"{sum(phase(F(1, j)) for j in (4, 5, 7, 16, 65, 2048))} atom checks passed")
    restricted()


if __name__ == "__main__":
    main()
