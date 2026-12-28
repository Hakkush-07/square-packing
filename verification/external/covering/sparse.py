"""Generate the common list and check the arithmetic of the sparse proof."""

import argparse
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

# A sine magnitude is a + b sqrt(2). Store the two coefficients exactly.
Sine = tuple[F, F]


def require(ok: bool, message: str) -> None:
    if not ok:
        raise AssertionError(message)


def levels(horizon: int) -> list[int]:
    n = 1
    result = []
    while n < horizon.bit_length():
        if n >= 4:
            result.append(n)
        n = 17 * n // 16 + 1
    return result


def radix(n: int) -> int:
    """Least integer with sixteenth power at least 2^n."""
    x = 2**n - 1
    for _ in range(4):
        x = isqrt(x)
    return x + 1


def magnitudes(n: int) -> list[Sine]:
    u = F(1, 2**n)
    d = radix(n)
    result = [(u, F(0))]
    result.extend((u + u / d**i, F(0)) for i in range(1, 17))
    half = F(1, 4 * 2**((n + 1) // 2))
    a, b = (F(0), half) if n % 2 else (half, F(0))
    return result + [(a, b), (a + u / 4, b)]


def common_list(horizon: int) -> dict[Sine, int]:
    """Remember the first level producing each distinct magnitude."""
    entries = {}
    for n in levels(horizon):
        for pair in magnitudes(n):
            entries.setdefault(pair, n)
    return entries


def display(horizon: int) -> None:
    entries = common_list(horizon)
    print(f"N = {horizon}, {2 * len(entries)} nonzero tilts plus upright")
    print("Use both signs of arcsin(s).")
    print("First exponent   s")
    for (a, b), n in entries.items():
        terms = ([str(a)] if a else []) + ([f"{b} sqrt(2)"] if b else [])
        print(f"{n:14d}   {' + '.join(terms)}")


def mesh(n: int, fraction: F) -> None:
    u = F(1, 2**n)
    d = radix(n)
    target = fraction * u
    remaining = target
    advance = baseline = F(0)
    for i in range(1, 17):
        gap = u / d**i
        q = remaining // gap
        require(0 <= q <= d, "invalid digit")
        remaining -= q * gap
        advance += q * u + (d - q) * (u + gap) - 8 * u**2
        baseline += d * (u + gap) - 8 * u**2
    require(0 <= remaining <= u**2, "mesh error")
    require(advance == baseline - target + remaining, "displacement mismatch")


def crossing(n: int, a: F) -> None:
    """Two exact floors even when sqrt(2^n) is irrational."""
    v = 2**n
    # t = 1/(4 sqrt(v)), q = floor(a/t).
    q = isqrt(16 * a**2 * v // 1)
    require(q**2 <= 16 * a**2 * v < (q + 1)**2, "incorrect step count")
    # k = floor(4va - q sqrt(v)). Round the subtracted radical up
    # after multiplying by the denominator of 4va.
    y = 4 * v * a
    radicand = (q * y.denominator)**2 * v
    k = (y.numerator - isqrt(radicand - 1) - 1) // y.denominator
    require(0 <= k <= q, "too many long steps")
    z = y - k
    require(z >= 1 and (z - 1)**2 < q**2 * v <= z**2, "incorrect landing")
    require(q**2 <= 64 * v, "crossing cost")


def check() -> None:
    table = Path(__file__).with_name("README.md").read_text(encoding="utf-8").splitlines()
    examples = {16: "16", 32: "32", 100: "100", 1000: "1000", 10**6: "$10^6$", 10**12: "$10^{12}$"}
    last = {}
    horizons = sorted([1, 2, 15, 17, 31, *examples, 2**94, 2**256, 2**1024, 2**4096])
    for horizon in horizons:
        indices = levels(horizon)
        entries = common_list(horizon)
        require(last.items() <= entries.items(), "list lost an earlier tilt")
        last = entries
        require(len(entries) <= 19 * len(indices), "too many magnitudes")
        for a, b in entries:
            require(a >= 0 and b >= 0 and a + b > 0, "nonpositive sine")
            require(a <= F(1, 2) and 2 * b**2 <= (F(1, 2) - a)**2, "tilt outside range")
        if horizon in examples:
            row = f"| {examples[horizon]} | {len(indices)} | {2 * len(entries)} |"
            require(row in table, f"missing or inconsistent README row for N={horizon}")
        if horizon == 16:
            require(len(entries) == 17, "two coincidences expected at the first level")
        for i, n in enumerate(indices):
            require(16 <= 2**n <= horizon, "level outside horizon")
            require(17**i <= n * 16**i, "insufficient exponent growth")
    print(f"{len(horizons)} nested lists through N = 2^4096 and {len(examples)} table rows passed")

    # Test selection at and around exact powers. The two depths use
    # the same horizon, with p^94 equal to that horizon here.
    for p in [2, 3, 5, 7, 16, 31, 32, 33, 127, 128, 129, 2**36]:
        indices = levels(p**94)
        for a, b in [(2, 3), (3, 4)]:
            n = next(n for n in indices if p**(16 * a) <= 2**n)
            require(2**n <= 2 * p**(17 * a), "level overshoot")
            require(radix(n) * 2**n <= 4 * p**(17 * a + b), "digit budget")
    require(512**11 >= 2**94 and 512**10 < 2**94, "group size")
    # Mass and error terms at the fine scale both decay as p^(-2).
    require(94 - 64 <= 37 and 94 - 96 == 37 + 55 - 94 == -2, "localization exponent")
    require(514 + 4 * 64 == 770 and 514 + 256 * (1 + 2 * 770) == 395010, "band coefficient")
    require(4 * 44 * 395010 == 69521760, "absorption cutoff")
    print("24 scale choices and band constants passed")

    sample = [4, 5, 7, 13, 16, 17, 31, 32, 53, 77, 95, 126, 180, 255]
    for n in sample:
        d = radix(n)
        require((d - 1)**16 < 2**n <= d**16, "radix rounding")
        for j in range(65):
            mesh(n, F(j, 64))
            crossing(n, 1 + F(j, 64))
    print(f"{65 * len(sample)} digit displacements and {65 * len(sample)} crossings passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", type=int, metavar="N", dest="horizon",
                        help="print the exact common list through side N")
    args = parser.parse_args()
    if args.horizon is None:
        check()
    elif args.horizon < 1:
        parser.error("N must be a positive integer")
    else:
        display(args.horizon)
