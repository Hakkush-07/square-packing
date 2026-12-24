"""Evaluate the fixed-tilt construction with exact rational inputs.

Usage: python3 fixed_tilt.py 1/2 1/10 [--k 14000]
Theorem 2 of Extra squares and a fixed tilt supplies the geometry.
"""

import argparse
from fractions import Fraction as Q
from math import ceil, floor


def require(condition, message):
    if not condition:
        raise ValueError(message)


def parameters(alpha, delta, k=None):
    """Return the common tilt, offset and count for a grid of side k."""
    alpha, delta = Q(alpha), Q(delta)
    require(0 < alpha < 2 and 0 < delta < 1 - alpha / 2,
            "Require 0 < alpha < 2 and 0 < delta < 1 - alpha/2")
    K = ceil(27 / (2 * delta**3))
    if k is None:
        k = K
    require(type(k) is int and k >= K, f"Choose an integer k >= {K}")

    t0 = 3 / delta
    t = t0 + alpha / (3 * (t0 + 1)**2)
    r = 1 / t
    q = ceil(t**2 / 2)
    h = alpha / 2 + 3 * r
    H = q - 1 + h
    z = 2 * r - r**2
    D = q**2 + 1
    B = D - H**2
    require(3 < t0 < t and t**3 < 2 * K + alpha, "choice of t")
    require(B > 0 and 1 < H < q and 0 < h < alpha / 2 + delta < 1, "height")

    # A pair (x, y) represents x + y sqrt(B), including when B is a square.
    def rational(x):
        return Q(x), Q(0)

    def add(*values):
        return tuple(sum(column) for column in zip(*values))

    def scale(v, n):
        return v[0] * n, v[1] * n

    def multiply(v, w):
        x, y = v
        a, b = w
        return x * a + B * y * b, x * b + y * a

    def positive(v):
        x, y = v
        if y == 0:
            return x > 0
        if x * y >= 0:
            return y > 0
        return x * (x**2 - B * y**2) > 0

    u = H / D, Q(q, D)
    c = q * H / D, Q(-1, D)
    require(positive(c) and positive(u) and positive(add(rational(z), scale(u, -1))),
            "tilt coordinates")
    require(add(multiply(c, c), multiply(u, u)) == rational(1), "unit vector")
    require(add(scale(c, q), u) == rational(H), "band height")
    require(positive(add(rational(K + 1 - q), scale(c, -1), scale(u, -q))), "width at K")
    require(positive(add(rational(3 * r), scale(u, -1))), "growth margin")

    loss = scale(add(rational(2), multiply(u, c), scale(multiply(u, u), -2)), q)
    for n in {K, k}:
        X = n + alpha / 2
        side = add(rational(n + h), scale(u, -1))
        excess = add(multiply(side, side), scale(loss, -1), rational(-X**2))
        require(positive(excess) and X**2 > n**2 + floor(alpha * n), "mean count")

    return dict(K=K, k=k, count=k**2 + floor(alpha * k), q=q, a=k + 1 - q,
                offset=h, B=B, cosine=c, sine=u)


def test():
    seen = 0
    for i in range(1, 40):
        alpha = Q(i, 20)
        for j in range(1, 40 - i):
            delta = Q(j, 40)
            first = parameters(alpha, delta)
            later = parameters(alpha, delta, first["K"] + 1009)
            keys = ("cosine", "sine", "B", "offset", "q")
            require(all(first[key] == later[key] for key in keys), "parameters changed")
            seen += 1
    require(seen == 741, "rational sample size")
    print(f"Checked {seen} rational parameter pairs at K and K + 1009.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("alpha", nargs="?", type=Q, default=Q(1, 2))
    parser.add_argument("delta", nargs="?", type=Q, default=Q(1, 10))
    parser.add_argument("--k", type=int, help="grid size (defaults to the first certified size)")
    parser.add_argument("--test", action="store_true", help="check the rational sample")
    args = parser.parse_args()
    if args.test:
        test()
        return
    try:
        values = parameters(args.alpha, args.delta, args.k)
    except ValueError as error:
        parser.error(str(error))
    for key, value in values.items():
        if isinstance(value, tuple):
            x, y = value
            print(f"{key} = {x} {'+' if y >= 0 else '-'} {abs(y)} sqrt(B)")
        else:
            print(f"{key} = {value}")


if __name__ == "__main__":
    main()
