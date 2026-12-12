"""A shifted mark and an edge point in the small-centre case."""
from common.centres import HALF, visit


def hit(lo, hi):
    x, y, z = lo
    _, Y, Z = hi
    # The shifted mark with the signs of the centre.
    if (60_000 - x)**2 + (60_000 - y)**2 + (HALF - z)**2 <= HALF**2:
        return True
    # A unit chord through (.5, 0) hits an xz midpoint.
    if (HALF - x)**2 + Y**2 <= 20_700**2:
        return True
    # The inscribed ball reaches the forbidden point one fifth along the edge.
    return (HALF - x)**2 + (HALF - y)**2 + (20_000 + Z)**2 <= HALF**2


if __name__ == "__main__":
    print("shifted: passed", visit([0] * 3, [HALF] * 3, hit), "nodes")
