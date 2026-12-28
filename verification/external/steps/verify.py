"""Exact witnesses for D(13) <= 12, D(18) <= 16, D(21) <= 18 and D(23) <= 19.

The first three layouts come from the figures at https://squaremath.org/cases/{n}.html.
The fourth uses the grid deficiency certificate reconstructed from the Squares
Project atlas. See the two certificate guides for sources and adaptations.

157 squares — Joost de Winter
308 squares — Evan Daniel
423 and 510 squares — Sergio Fernández Rubio (GeiserX)

Run with Python 3.8+ and no packages. Coordinates (x, y, t) are integers.
The center is (x/Q, y/Q), angle 2 atan(t/Q). Each certificate is checked
independently with integer arithmetic, without tolerances or network access.
"""
from pathlib import Path

Q = 10**6


def separated(i, j):
    """Strict separation on at least one of the two axes of i."""
    x, y, a, b, t = i
    X, Y, c, d, s = j
    u = (x-X)*a + (y-Y)*b
    v = (y-Y)*a - (x-X)*b
    return 2*s*max(abs(u), abs(v)) > Q*(t*s + abs(a*c+b*d) + abs(b*c-a*d))


def verify(k, n, data):
    seen = []
    for line in data.strip().splitlines():
        x, y, p = map(int, line.split())
        a, b, t = Q*Q-p*p, 2*Q*p, Q*Q+p*p
        if 2*t*min(x, y, k*Q-x, k*Q-y) <= Q*(abs(a)+abs(b)):
            raise ValueError(("wall", k, len(seen)))
        i = (x, y, a, b, t)
        for h, j in enumerate(seen):
            if not (separated(i, j) or separated(j, i)):
                raise ValueError(("pair", k, h, len(seen)))
        seen.append(i)
    if len(seen) != n:
        raise ValueError(("count", k, len(seen), n))
    print(f"{n} squares fit strictly below {k}. D({k}) <= {k*k-n}")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    for side, count, folder in ((13, 157, here), (18, 308, here), (21, 423, here),
                                (23, 510, here.parent / "grid-deficiency")):
        verify(side, count, (folder / "data" / f"{count}.txt").read_text(encoding="ascii"))
