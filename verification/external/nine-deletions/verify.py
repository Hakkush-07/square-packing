#!/usr/bin/env python3
"""Replay the nine-deletion certificates with integer geometry and exact mass tests."""

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import lzma
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
GROUPS = {
    "17": (17,), "18": (18,), "19": (19,), "20": (20,),
    "21-23": (21, 22, 23),  # Each side inherits from its predecessor.
    "24-26": (25,),         # The side-25 replay supplies both transfers.
}
FINE = (17, 18, 19, 23, 25)
GRID = 20


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unpack(k, work):
    """Check the original bytes, independently of the xz encoder and settings."""
    hashes = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, name = line.split()
        require(name not in hashes, f"duplicate hash for {name}")
        hashes[name] = digest
    parts = ["dat", "large", "small"]
    if k in FINE:
        parts.append("points")
    for part in parts:
        name = f"k{k}.{part}"
        src = ROOT / "data" / str(k) / (name + ".xz")
        sha = hashlib.sha256()
        with lzma.open(src) as stream, (work / name).open("wb") as out:
            while block := stream.read(1024 * 1024):
                sha.update(block)
                out.write(block)
        require(sha.hexdigest() == hashes.get(name), f"SHA-256 mismatch for {name}")


def build(work, cxx):
    flags = ["-std=c++17", "-O3", "-march=native", "-fno-strict-aliasing", "-pthread"]
    if sys.platform == "darwin" and "SDKROOT" not in os.environ:
        # Use the SDK paired with the selected Xcode toolchain.
        sdk = subprocess.check_output(["xcrun", "--sdk", "macosx", "--show-sdk-path"], text=True)
        flags.extend(["-isysroot", sdk.strip()])
    subprocess.run([cxx, *flags, ROOT / "verify.cpp", "-o", work / "verify"], check=True)


def replay(k, work, jobs):
    """Only a fresh successful process may supply local bounds."""
    files = [work / f"k{k}.{ext}" for ext in ("dat", "large", "small")]
    cmd = [work / "verify", *files, str(jobs)]
    return subprocess.run(cmd, check=True, stdout=subprocess.PIPE, text=True).stdout.splitlines()


def integers(line, count):
    fields = line.split()
    require(len(fields) == count, f"expected {count} integers, got {len(fields)}")
    return tuple(map(int, fields))


def budget(k):
    """Lean exports the same three integers for every side, including transfers."""
    rows = [integers(line, 4) for line in (ROOT / "inputs.txt").read_text("ascii").splitlines()]
    require([r[0] for r in rows] == list(range(17, 27)), "missing or unordered budgets")
    return rows[k-17][1:]


@dataclass
class Table:
    k: int
    density_unit: int
    ends: tuple
    rows: Counter
    line_mass: int  # in units 1/(GRID * density_unit)
    need: int       # in units 1/credit_unit

    @property
    def credit_unit(self):
        return self.density_unit << 26

    @property
    def corner(self):
        return 19 if self.k in (22, 23) else 0  # twice the inherited side


def read_table(k, work):
    """Recompute all costs independently of the C++ interval decomposition."""
    with (work / f"k{k}.dat").open(encoding="ascii") as stream:
        def read(n):
            return integers(stream.readline(), n)

        side, grid, ny, nx, unit = read(5)
        require((side, grid, unit) == (k, GRID, 1 << (25 if k == 20 else 24)),
                f"wrong table or density scale for side {k}")
        require(0 < ny <= 10*k and 0 < nx <= 10*k, "invalid grid dimensions")
        heights = read(ny)
        ends = read(nx + 1)
        require(0 < heights[0] and heights[-1] <= 10*k, "height outside quarter")
        require(ends[0] == 0 and ends[-1] == 10*k, "incorrect interval endpoints")
        for axis in (heights, ends):
            require(all(a < b for a, b in zip(axis, axis[1:])), "unordered grid")
        count, = read(1)
        require(0 < count <= 200000, "invalid selector count")
        rows = Counter()
        mass = 0
        for _ in range(count):
            i, j, density, *shift = read(17)
            require(0 <= i < ny and 0 <= j < nx, "selector outside grid")
            require(0 < density <= 8*unit and max(map(abs, shift)) <= 256,
                    "density or directional shift out of range")
            left, right = ends[j:j+2]
            rows[heights[i], left, right, tuple(shift), density] += 1
            mass += 8 * (right - left) * density
        n, num, den = read(3)
        require(n == k*k-9 and 990000000 <= num <= den == 10**9, "bad target")
        require(not stream.read().strip(), "trailing table entries")
        need = ((num*unit + den-1) // den) << 26
        line, _, threshold = budget(k)
        require((mass, need) == (line, threshold), f"k={k} line mass or threshold mismatch")
        return Table(k, unit, ends, rows, mass, need)


def inherit(previous, current, weights):
    """Copy a verified lower left corner, checking positions in physical units."""
    edge = current.corner
    if not edge:
        return {}
    require(previous is not None and previous.k == current.k-1 and edge < previous.k,
            "missing predecessor for corner")
    require(previous.density_unit == current.density_unit and previous.need >= current.need,
            "incompatible predecessor scale or threshold")

    def inside(table):
        cut = edge * (GRID // 2)
        require(cut in table.ends, "corner cuts an interval")
        return {r: m for r, m in table.rows.items() if r[0] <= cut and r[2] <= cut}

    require(inside(previous) == inside(current), "corner selectors differ")
    return {(i, j): weight for (i, j), weight in weights.items() if j <= edge}


def point_orbit(i, j, side):
    """Distinct physical points in an orbit, with side in grid units."""
    return {(x, y) for a, b in ((i, j), (j, i))
            for x in (a, side-a) for y in (b, side-b)}


def support(k, box):
    """Find guaranteed point claims. Centres use fortieths, points use tenths."""
    a, b, c, d, lo, hi = box
    # Side 23 records no slope. Only its inscribed disk is available.
    radius = 20 if k == 23 else 28
    limit = 10*k if k <= 19 else 5*k
    seen = set()
    for i in range(max(0, (b-radius+3)//4), min(limit, (a+radius)//4)+1):
        x0, x1 = 4*i-b, 4*i-a
        for j in range(max(0, (d-radius+3)//4), min(limit, (c+radius)//4)+1):
            y0, y1 = 4*j-d, 4*j-c
            dist2 = max(x0*x0, x1*x1) + max(y0*y0, y1*y1)
            if dist2 > 400:
                if k == 23 or dist2 > 800:
                    continue
                # Bound the two projections on the tile normals for every
                # corner of the centre rectangle and both ends of the slope band.
                largest = max(max(-128*x0-t*y0, 128*x1+t*y1, -128*y0+t*x1, 128*y1-t*x0)
                              for t in (lo, hi))
                if largest*largest > 400*(128*128 + lo*lo):
                    continue
            x, y = min(i, 10*k-i), min(j, 10*k-j)
            key = min(x, y), max(x, y)
            # At 17–19 charge each distinct location. At 23 and 25
            # the original test only uses one representative per orbit.
            if k <= 19 or key not in seen:
                yield key
                seen.add(key)


def read_points(k, work, inherited):
    # Lift the inherited half-grid into tenths before adding new point masses.
    weights = {(5*i, 5*j): w for (i, j), w in inherited.items()}
    with (work / f"k{k}.points").open(encoding="ascii") as stream:
        for line in stream:
            i, j, w = integers(line, 3)
            require(0 <= i <= j <= 5*k and w > 0, "invalid point orbit")
            weights[i, j] = weights.get((i, j), 0) + w
    return weights


def check_coverage(table, weights, lines):
    """Check every residual demand and reject incomplete or inconsistent output."""
    k = table.k
    require(len(lines) >= 2 and lines[0].startswith("case ") and lines[-1].startswith("end "),
            "missing replay header or footer")
    *header, roots, leaves, corner = integers(lines[0][5:], 9)
    require(header == [k, table.rows.total(), table.line_mass, GRID*table.density_unit,
                       table.need, table.credit_unit] and corner == table.corner, "case mismatch")
    done, tested, extra, uses, rects, points = integers(lines[-1][4:], 6)
    require(done == roots > 0 and tested == leaves >= roots, "incomplete geometric replay")
    require(extra >= 0 and (k <= 18 or extra == 0), "unexpected refinements")
    require(0 < rects + points == len(lines)-2 and rects + points <= uses <= leaves+extra,
            "inconsistent residual count")
    require((points == 0 if k in FINE else rects == 0), "incorrect demand type")
    seen = set()
    for line in lines[1:-1]:
        if k in FINE:
            require(line.startswith("rect "), "expected a centre rectangle")
            *box, w = integers(line[5:], 7)
            a, b, c, d, lo, hi = box
            require(a <= b and c <= d and 0 <= lo <= hi <= 128 and (k != 23 or hi == 0),
                    "invalid centre or slope bounds")
            key = tuple(box)
            paid = sum(weights.get(p, 0) for p in support(k, box))
            require(paid >= w, f"k={k} insufficient point mass for {box}, {paid} < {w}")
        else:
            require(line.startswith("point "), "expected a half-grid point")
            i, j, w = integers(line[6:], 3)
            require(0 <= i <= j <= k, "invalid half-grid indices")
            key = i, j
            weights[key] = max(weights.get(key, 0), w)
        require(0 < w < table.credit_unit//100 and key not in seen, "bad or repeated demand")
        seen.add(key)
    print(f"k={k} checked {leaves+extra:,} final boxes and {len(seen):,} distinct demands")


def reflections(row, side):
    """Four horizontal images, including multiplicity. See PROOF.md, Section 9."""
    h, left, right, f = row
    swap = f[7:] + f[:7]
    return (row,
            (h, side-right, side-left, swap),
            (side-h, left, right, tuple(-v for v in swap)),
            (side-h, side-right, side-left, tuple(-v for v in f)))


def transfer(source, weights, k):
    """Restrict the side-25 measure to the required corner, then symmetrize."""
    require(source.k == 25 and k in (24, 26), "invalid transfer")
    # The corner extends k/2 + 3/4 along each axis. Retain whole intervals.
    cut = 10*k + 15
    full = Counter()
    for (h, left, right, f, density), count in source.rows.items():
        for row in reflections((h, left, right, f), GRID*source.k):
            if row[0] <= cut and row[1] <= cut:
                full[row] += count * density

    # Use the largest retained density on every member of each new orbit.
    # Each horizontal measure also contributes its transpose.
    target = {}
    for row, density in full.items():
        key = min(reflections(row, GRID*k))
        target[key] = max(target.get(key, 0), density)
    mass = 0
    for row, density in target.items():
        images = set(reflections(row, GRID*k))
        require(all(density >= full[p] for p in images), "density decreased in transfer")
        mass += 2 * len(images) * (row[2] - row[1]) * density

    points = {}
    for (i, j), w in weights.items():
        for x, y in point_orbit(i, j, 10*source.k):
            if 2*max(x, y) <= cut:
                key = min(point_orbit(x, y, 10*k))
                points[key] = max(points.get(key, 0), w)
    debit = sum(len(point_orbit(i, j, 10*k)) * w for (i, j), w in points.items())
    return mass, debit


def compare(k, mass, debit, need):
    # Common denominator 20 * 2^26 * density_unit. The decimal is display only.
    lhs = (mass << 26) + GRID * debit
    rhs = GRID * (k*k-9) * need
    require(lhs < rhs, f"k={k} mass test failed, {lhs} >= {rhs}")
    require((mass, debit, need) == budget(k), f"k={k} replay disagrees with Lean budget")
    ratio = Fraction(lhs, GRID * need)
    print(f"k={k}  line={mass}  points={debit}  threshold={need}  M/theta={float(ratio):.12f}")
    print(f"PASS  {lhs} < {rhs}  s({k*k-9}) = {k}", flush=True)


def finish(table, weights, lines):
    check_coverage(table, weights, lines)
    k = table.k
    side = (10 if k in FINE else 2) * k
    # Side 20 pays for all eight images even when some coincide.
    debit = sum((8 if k == 20 else len(point_orbit(i, j, side))) * w
                for (i, j), w in weights.items())
    compare(k, table.line_mass, debit, table.need)
    if k == 25:
        for target in (24, 26):
            mass, debit = transfer(table, weights, target)
            compare(target, mass, debit, table.need)


def verify_group(group, work, jobs, inputs_only):
    previous = None
    weights = {}
    for k in GROUPS[group]:
        unpack(k, work)
        table = read_table(k, work)
        weights = inherit(previous, table, weights)
        if k in FINE:
            weights = read_points(k, work, weights)
        print(f"k={k} checked input hashes and table ({table.rows.total():,} rows)", flush=True)
        if not inputs_only:
            finish(table, weights, replay(k, work, jobs))
        previous = table


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", choices=GROUPS, help="default: all six groups")
    parser.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    parser.add_argument("--inputs-only", action="store_true",
                        help="check hashes and input formats without proving coverage")
    args = parser.parse_args()
    if not 1 <= args.jobs <= 256:
        parser.error("--jobs must lie between 1 and 256")
    with TemporaryDirectory(prefix="nine-deletions-") as directory:
        work = Path(directory)
        if not args.inputs_only:
            build(work, args.cxx)
        for group in ([args.group] if args.group else GROUPS):
            verify_group(group, work, args.jobs, args.inputs_only)
    if args.inputs_only:
        print("Input checks only. Geometry and mass comparisons were skipped.")


if __name__ == "__main__":
    main()
