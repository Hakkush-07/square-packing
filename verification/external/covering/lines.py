"""Exact examples for the line certificates in SquarePacking.Covering."""

from fractions import Fraction as F
from itertools import product
from math import isqrt


def require(ok: bool, message: str) -> None:
    if not ok:
        raise AssertionError(message)


def near_integer(s2: F, m: int, d: int) -> bool:
    """Test dist(m cos, Z) <= |sin|/(8d) with rational squared sine."""
    y = m * m * (1 - s2)
    floor = isqrt(y.numerator // y.denominator)
    for z in (floor, floor + 1):
        # Squaring the distance gives h <= 2 z sqrt(y).
        # A nonpositive h passes before we square a second time.
        h = y + z * z - s2 / (64 * d * d)
        if h <= 0 or h * h <= 4 * z * z * y:
            return True
    return False


def certificate(squared_sines: list[F], d: int) -> tuple[int, int, F]:
    """Add tilts in decreasing order until all remaining tilts are small."""
    sines = sorted(squared_sines, reverse=True)
    boxes = 1
    active = 0
    for s2 in sines:
        if s2 <= F(1, (4 * d * boxes) ** 2):
            break
        width2 = 64 * d * d / s2
        floor = isqrt(width2.numerator // width2.denominator)
        boxes *= floor + (floor * floor < width2)
        active += 1
        require(boxes <= (33 * d * d) ** (2**active - 1), "box bound failed")

    for m in range(1, boxes + 1):
        if not all(near_integer(s2, m, d) for s2 in sines[:active]):
            continue
        require(all(s2 <= F(1, (4 * d * m) ** 2) for s2 in sines[active:]),
                "omitted tilt too large")
        k = 2 * d * m
        eta = F(1, 4 * d * m * m)
        mass = F(k * (k * m - 1), m) / (1 - eta)
        saving = k * k - mass
        require(saving == d / (1 - eta) > d, "wrong saving")
        return m, k, saving
    raise AssertionError("no simultaneous spacing")


def chord_length(s: F, c: F, offset: F) -> F:
    if s == 0:
        return F(int(abs(offset) <= F(1, 2)))
    return max(F(0), min(s, (s + c) / 2 - abs(offset))) / (c * s)


def diagram_checks() -> None:
    """Check the side-three example and a translation onto two grid lines."""
    def lengths(s: F, c: F, x: F) -> list[F]:
        chords = [chord_length(s, c, x - F(j, 5)) for j in range(1, 15)]
        return [h for h in chords if h > 0]

    require(lengths(F(0), F(1), F(4, 5)) == [1] * 5, "upright chords")
    require(lengths(F(0), F(1), F(9, 10)) == [1] * 6, "closed edges on grid lines")
    tilted = lengths(F(3, 5), F(4, 5), F(2))
    require(tilted == [F(h, 24) for h in (5, 15, 25, 30, 25, 15, 5)], "tilted chords")
    require(sum(tilted) == 5, "tilted total length")


def chord_checks() -> int:
    """A continuous, piecewise linear sum reaches its extrema at breakpoints."""
    count = 0
    for a, b, n in [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29)]:
        s, c = F(a, n), F(b, n)
        require(s * s + c * c == 1 and 0 < s <= c, "invalid direction")
        for m in range(1, 44):
            bound = abs(m * c - round(m * c)) / (m * m * c * s)
            for i, j in product((-1, 1), repeat=2):
                x = ((i * c + j * s) / 2) % F(1, m)
                total = sum(chord_length(s, c, x - F(r, m)) for r in range(-m - 1, m + 2)) / m
                require(abs(total - 1) <= bound <= s / m, f"chord error at {s=}, {m=}, {x=}")
                count += 1
    return count


def main() -> None:
    for label, sines, d, expected in [
        ("Upright only", [], 1, (1, 2, F(4, 3))),
        ("Sines 5/13 and 3/5", [F(25, 169), F(9, 25)], 10, (65, 1300, F(1690000, 168999))),
        ("45 degrees", [F(1, 2)], 10, (41, 820, F(672400, 67239))),
        ("30 and 45 degrees", [F(1, 4), F(1, 2)], 2, (82, 328, F(107584, 53791))),
        ("45 degrees and sine 1/100000", [F(1, 2), F(1, 10**10)], 3, (17, 102, F(10404, 3467))),
        ("30 degrees", [F(1, 4)], 5, (15, 150, F(22500, 4499))),
    ]:
        m, k, saving = certificate(sines, d)
        require((m, k, saving) == expected, f"unexpected certificate for {label}")
        print(f"{label}, d={d}, m={m}, k={k}, saving >= {saving}")
    diagram_checks()
    print(f"Diagram, closed edges and {chord_checks()} chord breakpoint checks passed")


if __name__ == "__main__":
    main()
