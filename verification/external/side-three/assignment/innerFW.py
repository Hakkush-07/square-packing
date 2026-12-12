"""Face estimate in the small-centre case."""
from common.centres import HALF, visit


def chord(lo, hi):
    # A unit chord at (.5, min(y, .175)) gives a segment hit.
    return (HALF - lo[0])**2 + max(0, hi[1] - 17_500)**2 <= 20_700**2


if __name__ == "__main__":
    print("innerFW: passed", visit([0] * 3, [40_000] * 3, chord), "nodes")
