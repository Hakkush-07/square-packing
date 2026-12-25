"""Check the coincidence needed for the common corner of the two boards."""
from collections import Counter
from pathlib import Path
from fractions import Fraction

root = Path(__file__).resolve().parent

def corner(k):
    weights = Counter()
    with (root / str(k) / 'cover.txt').open() as f:
        board, rows, target = map(int, next(f).split())
        assert board == k and target == 997920000
        for _ in range(rows):
            row = list(map(int, next(f).split()))
            h = row[0]
            assert len(row) == 7 + 10*k
            if h < 145 * 2**26:
                for i,w in enumerate(row[7:7+145]):
                    if w:
                        weights[(i,*row[:7])] += w
        assert not f.read().strip()
    return weights

# A tile with both center coordinates <= 6.5 reaches strictly less than 7.25.
assert (Fraction(145,20)-Fraction(13,2))**2 > Fraction(1,2)
a,b=corner(17),corner(18)
assert a==b
print("PASS matching corner rows and segments", len(a))

def points(k):
    weights=Counter()
    with (root / str(k) / 'credits.txt').open() as f:
        n=int(next(f))
        for _ in range(n):
            a,b,m=map(int,next(f).split())
            assert 0<=a<=20*(k-1) and 0<=b<=20*(k-1)
            if max(a,b)<=260:
                weights[a,b]+=m
        assert not f.read().strip()
    return weights

# The shared center cells end at index 240 in the point coordinate system.
# A point with any index > 260 cannot earn a disk credit there.
# Reflected indices are at least 320, so only the original and transposed
# points can affect the result. Count both even for a diagonal point.
assert not (points(18)-points(17))
print("PASS common corner point dominance")
