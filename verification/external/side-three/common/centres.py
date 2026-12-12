"""Exact subdivisions of the small-centre boxes. All coordinates are scaled."""

S = 100_000
HALF = S // 2


def excluded(lo, hi):
    """Common exclusions for a unique face and a single edge midpoint."""
    x, y, z = lo
    X, Y, Z = hi
    if y > X or z > X:
        return True
    # Inscribed-ball tests at the two other face centres and an xz midpoint.
    norm_sq = X**2 + Y**2 + Z**2
    if norm_sq <= S * max(y, z, x + z - S // 4):
        return True
    # Four mutually incompatible misses.
    a = S // 4
    return max((x - a)**2, (X - a)**2) + (a + Y)**2 + (a + Z)**2 <= HALF**2


def visit(lo, hi, closes):
    """Count every box, including parents. Split closed intervals at a shared endpoint."""
    if excluded(lo, hi) or closes(lo, hi):
        return 1
    i = max(range(3), key=lambda k: hi[k] - lo[k])
    mid = (lo[i] + hi[i]) // 2
    if mid == lo[i]:
        raise ArithmeticError(f"unresolved box {lo} to {hi}")
    upper, lower = hi[:], lo[:]
    upper[i] = lower[i] = mid
    return 1 + visit(lo, upper, closes) + visit(lower, hi, closes)
