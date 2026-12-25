"""Independent integer price calculation. No geometry is checked here."""
from hashlib import sha256
from pathlib import Path
from fractions import Fraction
import sys

assert sys.argv[1:] in (["17"], ["18"])
base = Path(__file__).resolve().parent / sys.argv[1]
# Pin the same field and point data read by the Lean mass check.
digests = {
    "17": ("7b45d409611d5430ad8aec81bbded6dd1d94d2b4396c3e6dbcc55beb76e772e4",
           "6fc9f0120dca22291e1284d8a0e8c8b680ab6067e4e52f1d875683ec51895186"),
    "18": ("79c0d69177a61be94b97190cb24d89266c1e8d64d7a9c01f2dea326afea82a3a",
           "b1d08866d6dfce3b2bb15d590547a6153c702a6ccd47e0d5b648763c7bed727a"),
}
for name, expected in zip(("cover.txt", "credits.txt"), digests[base.name]):
    if sha256((base / name).read_bytes()).hexdigest() != expected:
        raise ValueError(f"Unexpected certificate {base.name}/{name}")

with (base / "cover.txt").open() as f:
    k, n, target = map(int, next(f).split())
    assert k == int(sys.argv[1]) and target == 997920000 and n == {17:1268,18:1346}[k]
    rows = [list(map(int, line.split())) for line in f]
    assert len(rows) == n
    assert all(len(row) == 7 + 10*k and min(row[7:]) >= 0 for row in rows)
    field = 8 * sum(sum(row[7:]) for row in rows)

with (base / "credits.txt").open() as f:
    n = int(next(f))
    cells = [tuple(map(int, line.split())) for line in f]
    assert len(cells) == len({(i, j) for i, j, w in cells}) == n
    assert all(0 <= i <= 20*(k-1) and 0 <= j <= 20*(k-1) and 0 < w < target for i, j, w in cells)
    bonus = 8 * sum(w for i, j, w in cells)

total = field + bonus
bound = k*k-8
assert total == {17: 280378745800, 18: 315326047760}[k]
assert total < bound*target
print("Field ticks", field)
print("Credit ticks", bonus)
print("Total", Fraction(total,target), "=", total/target)
print("Margin", Fraction(bound*target-total, target), "=", bound-total/target)
