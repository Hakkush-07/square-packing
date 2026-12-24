"""Exact witnesses for D(13) <= 12, D(18) <= 16, D(21) <= 18.

The layouts were reconstructed and numerically relaxed from the first
figures at https://squaremath.org/cases/{n}.html, then perturbed and
rounded to rational coordinates. Attribution follows those pages.

157 squares — Joost de Winter
308 squares — Evan Daniel
423 squares — Sergio Fernández Rubio (GeiserX)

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
    base = Path(__file__).resolve().parent / "data"
    for side, count in ((13, 157), (18, 308), (21, 423)):
        verify(side, count, (base / f"{count}.txt").read_text(encoding="ascii"))
