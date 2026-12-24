"""Integer checks for the separated-tilt paper and its middle-angle addendum."""
from fractions import Fraction as F
from math import isqrt


def run():
    n, a, b = 2048, 19794, 100000
    # Scale b*n^3. Round down, so we understate every square root cost.
    cost = [a * isqrt(k * n**5) for k in range(n + 1)]
    best = [0]
    margins = []
    for k in range(1, n + 1):
        best.append(max(
            best[j] + 2*b*(k*k-j*j)*(n-k) + 4*b*k - cost[k-j]
            for j in range(k)
        ))
        margins.append((cost[k] - 4*b*k - best[k], k))
    margin, end = min(margins)
    if margin < 0:
        raise ArithmeticError((margin, end))
    print("Minimum integer slack", margin, "at endpoint", end)
    if (margin, end) != (6488399962, 1440):
        raise ArithmeticError("Unexpected certificate data")
    # Independent recurrence, using the integral on intervals between levels.
    alt = [0]
    for k in range(1, n + 1):
        alt.append(max(
            alt[j] + 2*b*j*j*(k-j) + 4*b*k - cost[k-j]
            for j in range(k)
        ))
        if alt[k] + 2*b*k*k*(n-k) != best[k]:
            raise ArithmeticError(("Independent recurrence", k))
    print("Independent recurrence agrees at all", n, "positive endpoints")
    for m in (1, 2):
        power = F(128, 15)**3 * F(128*b, 5*a)**2 * m
        if power != F(m*27487790694400000, 2644666443):
            raise ArithmeticError(("Coefficient", m))
        floor = F(753522311, 10**8) if m == 1 else F(821721907, 10**8)
        if not (floor**8 < power < (floor+F(1, 10**8))**8):
            raise ArithmeticError(("Decimal bounds", m))
        print(f"m = {m}, recurrence: eighth power {power}, coefficient > {float(floor):.8f}")
        # Squaring the eighth power eliminates sqrt(15) from Section 18.1.
        analytic16 = (F(128, 15)**3 * F(128, 5)**2 * F(250, 3) * m)**2 / 15
        if analytic16 != F(m * 2**36, 30375)**2 * 15:
            raise ArithmeticError(("Analytic bound", m))
        low = F(737608900 if m == 1 else 804368209, 10**8)
        if not low**16 < analytic16 < (low + F(1, 10**8))**16:
            raise ArithmeticError(("Analytic decimal", m))
        print(f"m = {m}, analytic: coefficient > {float(low):.8f}")
        if m == 2:
            middle_angles(power, analytic16)


def middle_angles(power, analytic16):
    """Section K assumes the joint wall estimate. Only its arithmetic is checked here."""
    factor = (F(9, 4) / F(9, 8))**3
    eighth = factor * power
    if eighth != F(439804651110400000, 2644666443):
        raise ArithmeticError("Middle-angle eighth power")
    if not F(1065641472, 10**8)**8 < eighth < F(1065641473, 10**8)**8:
        raise ArithmeticError("Middle-angle recurrence decimal")
    sixteenth = factor**2 * analytic16
    if sixteenth != 15 * F(2**40, 30375)**2:
        raise ArithmeticError("Middle-angle analytic power")
    if not F(1043136510, 10**8)**16 < sixteenth < F(1043136511, 10**8)**16:
        raise ArithmeticError("Middle-angle analytic decimal")
    print("Given the joint estimate: analytic > 10.43136510, recurrence > 10.65641472")


if __name__ == "__main__":
    run()
