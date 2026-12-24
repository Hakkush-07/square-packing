"""Exact accounting and provenance for the two shortened square boards.

The mesh and selector expansion follow Joost de Winter's December 19
driver (MIT, see upstream/credits). All arithmetic is integral or rational.
"""

import csv
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

BASE = Path(__file__).resolve().parent
KNOTS = (-20, -7, -2, 0, 2, 7)
DIRECTIONS = [(20, t) for t in KNOTS] + [(-t, 20) for t in KNOTS]


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def rows(name):
    with (BASE / name).open(newline="", encoding="ascii") as stream:
        return list(csv.DictReader(stream))


def integers(path):
    return [list(map(int, line.split())) for line in path.read_text("ascii").splitlines()]


def original(n, units, selectors, changes):
    """Undo the ledger backwards and recover the exact December 19 bytes."""
    seeds = [s.copy() for s in selectors]
    old_size, increases, points, extra = {
        43: (3365, 6, 16, 16568064),
        58: (1386, 4, 31, 10847240),
    }[n]
    seen = set()
    added = 0
    for item in reversed(changes):
        index, w = int(item["row"]), int(item["added_weight"])
        require(1 <= index <= len(seeds) and index not in seen and w > 0, item)
        seen.add(index)
        added += 8*w
        if item["operation"] == "point":
            require(index == len(seeds) and index > old_size, item)
            x, y = Fraction(item["x"]), Fraction(item["y"])
            projections = [(a*x + b*y)*units/20 for a, b in DIRECTIONS]
            require(seeds.pop() == [w, *projections], item)
        else:
            require(item["operation"] == "increase" and index <= old_size, item)
            require(not item["x"] and not item["y"] and seeds[index-1][0] > w, item)
            seeds[index-1][0] -= w
    require(len(seeds) == old_size and len(selectors) == old_size + points, n)
    require(len(seen) == points + increases and added == extra, ("edit totals", n))
    lines = [str(old_size)] + [" ".join(map(str, s)) for s in seeds]
    return ("\n".join(lines) + "\n").encode("ascii")


def images(edge, selectors):
    """Expand all eight copies. The C++ primary and Lean each do this separately."""
    require(edge % 20 == 0, "nonintegral shift")
    for weight, *samples in selectors:
        value = dict(zip(DIRECTIONS, samples, strict=True))
        value.update({(-x, -y): -z for (x, y), z in list(value.items())})
        require(len(value) == 24, "missing signed direction")
        for swap in (False, True):
            for sx in (1, -1):
                for sy in (1, -1):
                    tag = [weight]
                    for a, b in DIRECTIONS:
                        x, y = sx*a, sy*b
                        shift = ((a if sx < 0 else 0) + (b if sy < 0 else 0)) * (edge//20)
                        tag.append(value[y, x] + shift if swap else value[x, y] + shift)
                    yield tag


@dataclass
class Board:
    k: int
    n: int
    r: int
    cut: int
    units: int
    lines: int
    selectors: int
    threshold: int
    margin: int

    @property
    def folder(self):
        return BASE / "data" / str(self.n)

    def mesh(self):
        m = self.k*self.r
        return [i*(self.units//self.r) - (0 if 2*i < m else self.cut//2 if 2*i == m else self.cut)
                for i in range(m+1)]

    def account(self, changes, sources):
        n, r, G = self.n, self.r, self.units
        m = self.k*r
        grid = self.mesh()
        require(G == (10**9 if r == 10 else 997920000) and G % r == 0, "scale")
        require(0 < self.cut <= G//8 and self.cut % 40 == 0 and self.cut*r < 2*G, "cut")
        lengths = [b-a for a, b in zip(grid, grid[1:])]
        require(grid[0] == 0 and min(lengths) > 0 and lengths == lengths[::-1], "mesh")
        lines = integers(self.folder / "lines.txt")
        require(len(lines) == m+1 and all(len(line) == m for line in lines), "line layout")
        require(lines == lines[::-1] and all(line == line[::-1] for line in lines), "reflections")
        require(all(0 <= w <= G for line in lines for w in line), "line weights")
        cost = 2*sum((w*r*lengths[j]+G-1)//G for line in lines for j, w in enumerate(line))
        require(cost == self.lines, ("line cost", n))

        head, *seeds = integers(self.folder / "selectors.txt")
        require(head == [len(seeds)] and all(len(s) == 13 and 0 <= s[0] <= G and
                all(abs(v) <= 40*G for v in s[1:]) for s in seeds), "selector layout")
        sources[f"data/{n}/lines.txt"] = (self.folder / "lines.txt").read_bytes()
        sources[f"data/{n}/selectors.txt"] = original(n, G, seeds, changes)
        tags = list(images(grid[-1], seeds))
        require(sum(t[0] for t in tags) == self.selectors, ("selector cost", n))
        require(all(abs(v) <= 22*G for t in tags for v in t[1:]), "image range")
        cost += self.selectors
        require(integers(self.folder / "points.txt") == [[0, self.threshold]], "threshold file")
        require(self.threshold == cost//n + 1 and 9*G <= 10*self.threshold <= 11*G, "threshold")
        require(n*self.threshold - cost == self.margin > 0, "margin")
        if n == 43:
            # A vertical reflection fixes the last seed. Even the farthest
            # corner of the target centre box lies inside its half-unit disk.
            point = seeds[-1]
            w, x, y = point[0], point[4], point[10]
            require(2*x == grid[-1] and 4*y == 9*G and w == 49000, "midline")
            dx = max(abs(1000*x - a*G) for a in (3331, 3332))
            dy = max(abs(1000*y - a*G) for a in (2218, 2219))
            require(dx*dx + dy*dy < (145*G)**2 < (500*G)**2, "inscribed disk")
            require(tags[-8:].count(point) == 2, "midline multiplicity")
            require(self.threshold - ((cost-8*w)//n + 1) == 9117, "threshold change")
        return grid, lines, tags


def checked_boards():
    sources = {name: (BASE / "upstream" / name).read_bytes()
               for name in ("src/cover.cpp", "src/selector_cross.cpp", "PROOF.md")}
    targets = {43: (7, 14, "868/125"), 58: (8, 10, "19951/2500")}
    changes = rows("changes.csv")
    require(len(changes) == 57, "edit count")
    result = []
    for row in rows("claims.csv"):
        keys = ("k", "n", "r", "shorten", "G", "L", "S", "T", "margin")
        b = Board(*(int(row[key]) for key in keys))
        require((b.k, b.r, row["side"]) == targets.pop(b.n), "wrong endpoint")
        require(row["relation"] == ">=" and row["cross"] == "yes", "claim")
        require(b.k**2-6 == b.n and Fraction(row["side"]) == b.k - Fraction(b.cut, b.units), b.n)
        edits = [item for item in changes if int(item["n"]) == b.n]
        result.append((b, *b.account(edits, sources)))
    require(not targets, "incomplete claim list")
    manifest = (BASE / "upstream.sha256").read_text("ascii").splitlines()
    for entry in manifest:
        digest, name = entry.split("  ")
        require(sha256(sources.pop(name)).hexdigest() == digest, name)
    require(not sources, "missing upstream digest")
    return result
