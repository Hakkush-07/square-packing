"""Check the two stored end walls and count the full four-orientation packing."""

import lzma
import struct
from bisect import bisect_left, bisect_right
from itertools import accumulate
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
T = 100_000_000  # ticks per unit
M = 128  # central stacks have slope -1/M
SIDE2 = 3_145_729  # twice the board side
CORE = 1_556_224
HEIGHT2 = SIDE2 - 2 * CORE
STACK = 16_641  # tiles in each stack
AXES = ((1, 0), (M, -1), (T, 12_573_795), (T, 11_792_545))
# Compressed file, twice the band length, number of stacks, tiles in one wall.
BANDS = (
    ("wall0.xz", SIDE2, 1_572_432, 3_179_005),
    ("wall1.xz", 2 * CORE, 1_555_792, 3_179_072),
)
CELL = 3 * T // 2
TILE = struct.Struct("<qqBH")  # compact storage after checking the ranges


def ceil_root(a, b=1):
    """Least integer at least sqrt(a/b), for positive integers a and b."""
    return 1 + isqrt((a - 1) // b)


def span(axis, normal):
    """Sum of absolute projections of the two unnormalized unit-square axes."""
    a, b = axis
    x, y = normal
    return abs(a*x + b*y) + abs(a*y - b*x)


def face_extent(axis, normal):
    """Outward-rounded support on this normal in doubled ticks."""
    a, b = axis
    return ceil_root((T * span(axis, normal))**2, a*a + b*b)


def threshold(axis, other):
    """Least integer projection certifying separation on an edge of axis."""
    a, b = axis
    c, d = other
    u, v = a*a + b*b, c*c + d*d
    k = span(other, axis)
    # 4*v*projection^2 must reach T^2*(sqrt(u*v) + k)^2.
    # Its left side is integral, so rounding up the radical term is exact.
    rhs = T*T*(u*v + k*k) + ceil_root(4 * T**4 * k*k * u*v)
    return ceil_root(rhs, 4*v)


LIMITS = tuple(tuple(threshold(a, b) for b in AXES) for a in AXES)


def separates(i, j, dx, dy):
    a, b = AXES[i]
    limit = LIMITS[i][j]
    return abs(a*dx + b*dy) >= limit or abs(a*dy - b*dx) >= limit


def decode(path, count):
    """Read exactly four columns of little-endian signed 64-bit deltas."""
    size = 8 * count
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=64 << 20)
    data = memoryview(decoder.decompress(path.read_bytes(), max_length=4*size + 1))
    if len(data) != 4*size or not decoder.eof or decoder.unused_data:
        raise ValueError(f"{path.name}: expected one XZ stream with {count} tiles")

    def column(start):
        deltas = struct.iter_unpack("<q", data[start:start + size])
        return accumulate(d for d, in deltas)

    return zip(*(column(i*size) for i in range(4)), strict=True)


def check_faces(tiles, length2, stacks):
    """Check all four faces and group tiles into horizontal strips."""
    # For wall width w, 2*T*M*w = T*(M*length - height - stacks*sqrt(M^2+1)).
    right = T*(M*length2 - HEIGHT2)//2 - ceil_root((T*stacks)**2 * (M*M + 1))
    if right <= 0:
        raise ValueError("No room for the end walls")
    margins = [(face_extent(a, (1, 0)), face_extent(a, (M, -1))) for a in AXES]
    rows = [bytearray() for _ in range(HEIGHT2*T//(2*CELL) + 1)]
    seen = set()
    for index, (x, y, i, piece) in enumerate(tiles):
        if not 0 <= i < len(AXES):
            raise ValueError(f"Tile {index}: unknown direction {i}")
        side, slope = margins[i]
        if (2*x < side or 2*y < side or HEIGHT2*T - 2*y < side
                or right - 2*(M*x - y) < slope):
            raise ValueError(f"Tile {index} at {(x, y)} crosses a wall face")
        seen.add(i)
        rows[y // CELL].extend(TILE.pack(x, y, i, piece))
    if len(seen) != len(AXES):
        raise ValueError("Expected all four directions in the wall")
    return rows


def check_pairs(rows):
    """Visit every pair with coordinate differences at most 1.5 units once."""
    pairs = joins = 0
    previous = []
    previous_x = []
    for packed in rows:
        row = sorted(TILE.iter_unpack(packed))
        xs = [tile[0] for tile in row]
        for pos, tile in enumerate(row):
            x, y, i, piece = tile
            # Same strip up to this position, then the preceding strip.
            start = bisect_left(xs, x - CELL, 0, pos)
            lo = bisect_left(previous_x, x - CELL)
            hi = bisect_right(previous_x, x + CELL)
            for other in row[start:pos] + previous[lo:hi]:
                xx, yy, j, label = other
                dx, dy = x - xx, y - yy
                if abs(dy) > CELL:
                    continue
                if not separates(i, j, dx, dy) and not separates(j, i, dx, dy):
                    raise ValueError(f"Overlapping tiles {tile} and {other}")
                pairs += 1
                joins += piece != label
        previous, previous_x = row, xs
    return pairs, joins


def verify():
    # (STACK + 1/M) / sqrt(1 + 1/M^2) must fit in the band height.
    if (2*M*STACK + 2)**2 > HEIGHT2**2 * (M*M + 1):
        raise ValueError("Central stacks exceed the band height")
    total = CORE**2
    pairs = joins = 0
    for filename, length2, stacks, count in BANDS:
        rows = check_faces(decode(HERE / filename, count), length2, stacks)
        checked, cross = check_pairs(rows)
        del rows
        print(f"{filename}: {count} tiles, {checked} nearby pairs, {cross} across pieces")
        pairs += checked
        joins += cross
        total += stacks * STACK + 2 * count

    waste4 = SIDE2**2 - 4*total
    if (total, waste4) != (2_473_902_629_914, 421_785):
        raise ValueError(f"Unexpected count or waste: {total}, {waste4}/4")
    if (pairs, joins) != (25_270_836, 6_493_418):
        raise ValueError(f"Unexpected pair counts: {pairs}, {joins}")
    print(f"Verified {total} tiles at side {SIDE2}/2 with waste {waste4}/4")


if __name__ == "__main__":
    verify()
