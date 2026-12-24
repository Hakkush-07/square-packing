"""Exact layouts of the overlapping corner, quarter and half families.

Coordinates are pairs of integers representing (a + b sqrt(M)) / scale.
Run with --test for all audits, or give k and an optional --csv path.
"""

import argparse
import csv
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificates import HALF, QUARTER, WIDTH, half_recipes, quarter_recipes, require


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def scale(x, n):
    return x[0] * n, x[1] * n


class Layout:
    def __init__(self, k, half=False, reflected=False):
        require(k >= (165 if half else 46), "k below the certified range")
        require(not (half and reflected), "reflection is only for the original quarter family")
        self.k = k
        self.half = half
        self.reflected = reflected or k == 46
        self.m = m = 5 if half else 3
        self.M = m*m + 1
        self.scale = 2 * m * self.M
        self.b = WIDTH[m] - 1
        self.w = (0, 2*m*(m*WIDTH[m] + 1))
        self.h = (-614*52, 121*52) if half else sub(self.w, self.num(self.b))
        self.side = add(self.num(k), self.h)

    def num(self, n):
        return n * self.scale, 0

    def root(self, x):
        return x[1] * self.M, x[0]

    def nonnegative(self, x):
        a, b = x
        if a >= 0:
            return b >= 0 or a*a >= self.M*b*b
        return b > 0 and self.M*b*b >= a*a

    def magnitude(self, x):
        return x if self.nonnegative(x) else scale(x, -1)

    def cell(self, x):
        a, b = x
        j = isqrt(b*b*self.M)
        # For b < 0, round the irrational multiple down, not towards zero.
        return (a + (j if b >= 0 else -j-1)) // (2*self.scale)

    def grid(self, x, y, w, h, part="grid"):
        for i in range(w):
            for j in range(h):
                yield (add(x, ((2*i+1)*self.scale//2, 0)),
                       add(y, ((2*j+1)*self.scale//2, 0)), 0, part)

    def strip(self, length, recipe):
        q, R, i, j = recipe
        require(length >= q, "strip too long")
        m, N = self.m, self.b + 1
        L = add(self.num(q), self.h)
        for t in range(1, N):
            X = ((2*t-1)*self.scale//2, 0)
            for r in range((i-t)//m):
                yield sub(self.w, X), ((2*r+1)*self.scale//2, 0), 0, "cap"
            for r in range((j-t)//m):
                yield X, sub(L, ((2*r+1)*self.scale//2, 0)), 0, "cap"
        for r in range(R):
            for a in range(N):
                x = (0, m*(1 + (2*a+1)*m))
                y = (2*i*self.M, 2*r*self.M + m*(2*a+1+m-2*N))
                yield x, y, 1, "band"
        yield from self.grid(self.num(0), L, self.b, length-q, "padding")

    def tiles(self):
        k, b, num = self.k, self.b, self.num
        if k == 46 or (self.reflected and k == 47):
            # This is the only construction with overlapping strip boxes.
            for x, y, sign, part in self.strip(34, (34, *QUARTER[34])):
                yield sub(self.w, x), sub(add(num(34), self.h), y), sign, "A-" + part
            for x, y, sign, part in self.strip(33, (33, *QUARTER[33])):
                yield add(num(13), y), add(num(33), x), -sign, "B-" + part
            yield from self.grid(num(0), add(num(34), self.h), 13, 12)
            yield from self.grid(self.w, num(0), 33, 33)
            if k == 47:
                yield from self.grid(add(num(46), self.h), num(0), 1, 46, "border")
                yield from self.grid(num(0), add(num(46), self.h), 47, 1, "border")
            return
        left, right = half_recipes(k) if self.half else quarter_recipes(k)
        for x, y, sign, part in self.strip(k-b, left):
            yield x, y, sign, "A-" + part
        for x, y, sign, part in self.strip(k-b-1, right):
            if self.reflected:
                yield add(num(b+1), y), add(num(k-b), x), -sign, "B-" + part
            else:
                yield add(num(b+1), y), sub(self.side, x), sign, "B-" + part
        yield from self.grid(num(0), add(num(k-b), self.h), b+1, b)
        yield from self.grid(add(num(b), self.h), num(0), k-b, k-b)

    def separated(self, dx, dy, t, u):
        # Project on both edge normals of each tile, multiplying by M.
        m, M = self.m, self.M
        if t == u:
            need = self.num(M)
        elif t*u < 0:
            need = self.num(m*m + m)
        else:
            need = (M*self.scale//2, (m+1)*self.scale//2)
        for z in (t, u) if t != u else (t,):
            if z == 0:
                a, b = scale(dx, M), scale(dy, M)
            else:
                a = self.root(add(scale(dx, m), scale(dy, z)))
                b = self.root(sub(scale(dy, m), scale(dx, z)))
            if (self.nonnegative(sub(self.magnitude(a), need)) or
                    self.nonnegative(sub(self.magnitude(b), need))):
                return True
        return False

    def audit(self, tiles, width, height):
        cells = {}
        signs = set()
        count = 0
        for x, y, sign, _ in tiles:
            require(sign in (-1, 0, 1), "unknown tilt")
            radius = (0, self.m*(self.m+1)) if sign else (self.scale//2, 0)
            for v in (x, y, sub(width, x), sub(height, y)):
                require(self.nonnegative(sub(v, radius)), ("wall", self.k, count))
            I, J = self.cell(x), self.cell(y)
            # A gap of two in either coordinate exceeds the sum of half-widths.
            for i in range(I-1, I+2):
                for j in range(J-1, J+2):
                    for X, Y, t, index in cells.get((i, j), ()):
                        if not self.separated(sub(X, x), sub(Y, y), sign, t):
                            raise ValueError(("overlap", self.k, count, index))
            cells.setdefault((I, J), []).append((x, y, sign, count))
            signs.add(sign)
            count += 1
        return count, signs

    def check(self):
        count, signs = self.audit(self.tiles(), self.side, self.side)
        require(signs == ({-1, 0, 1} if self.reflected else {0, 1}), ("angles", signs))
        require(count >= self.k**2 + self.k//(2 if self.half else 4), ("count", count))
        # Exact counts quoted in the figures and the results pages.
        examples = {165: 27308} if self.half else {46: 2127, 47: 2220}
        if self.k in examples:
            require(count == examples[self.k], ("example", self.k, count))
        print(f"k={self.k}, {count} squares, {len(signs)} orientations, M={self.M}, "
              f"denominator={self.scale}")


def test():
    for k in (46, 47, 48, 52, 56, 60):
        Layout(k, reflected=True).check()
    for k in (47, 48, 52, 56, 60, 64):
        Layout(k).check()
    for k in (165, 166, 174):
        Layout(k, half=True).check()
    # Exercise each cap transition including the reset, on the unpadded strip.
    board = Layout(165, half=True)
    bases = [(q, *row) for q, row in HALF.items()]
    cycle = [next(half_recipes(k)) for k in range(175, 216, 10)]
    for q, R, i, j in bases + cycle:
        count, signs = board.audit(board.strip(q, (q, R, i, j)), board.w,
                                   add(board.num(q), board.h))
        require(count == 31*R + 81 + 81 + 6*(j-31) and signs == {0, 1}, ("strip", q))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("k", type=int, nargs="?")
    p.add_argument("--test", action="store_true")
    p.add_argument("--half", action="store_true", help="half coefficient, k >= 165")
    p.add_argument("--reflected", action="store_true", help="original three-angle quarter layout")
    p.add_argument("--csv", type=Path, help="export centers to a new file")
    args = p.parse_args()
    if args.test:
        test()
        return
    if args.k is None:
        p.error("choose k or --test")
    if args.k < (165 if args.half else 46) or (args.half and args.reflected):
        p.error("choose k >= 46 for the quarter family, or k >= 165 for --half without reflection")
    board = Layout(args.k, args.half, args.reflected)
    board.check()
    if args.csv:
        with args.csv.open("x", newline="") as out:
            writer = csv.writer(out)
            writer.writerow(["x_a", "x_b", "y_a", "y_b", "tilt_sign", "part"])
            for x, y, sign, part in board.tiles():
                writer.writerow([*x, *y, sign, part])


if __name__ == "__main__":
    main()
