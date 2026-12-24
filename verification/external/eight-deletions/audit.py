"""Recompute the mass, test limiting positions and clip rational polygons.

Only the C subdivision checks a continuum of tile positions and angles.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import accumulate
from hashlib import sha256
from pathlib import Path
from random import Random
from math import floor, ceil
import subprocess

root = Path(__file__).resolve().parent
DIGEST = {
    19: 'f2fd1c1bed682773db83b279fa4e107ca5d8b8949c2ce12384c2b5df85cabf58',
    20: '49e035fd26a5aed6b96421d79c6671b73d11fbcbfb4bc140f6820af75f326616',
    21: '97b49e87619689de6b9cfce2bae725a2488dbd318c16880e75588c4d99fd7365',
}
COST = {19: 3493142014025008, 20: 969767858077376, 21: 1071195987314708}
MESH = {19: 48, 20: 24, 21: 24}
S = 2 ** 32
tick = 144 * 2 ** 44
xp = 2 ** 48
up = 2 ** 50


@dataclass(frozen=True)
class Table:
    cells: list[list[int]]
    lines: list[list[int]]
    mass: int
    mesh: int

    @property
    def unit(self):
        return self.mesh**2 * S


def check(ok, what):
    if not ok:
        raise ValueError(what)


def table(path, side):
    Q = MESH[side]
    h = Q * side // 2
    buf = Path(path).read_bytes()
    check(sha256(buf).hexdigest() == DIGEST[side], 'certificate hash mismatch')
    tag, k, q, s, *values = buf.split()
    check((tag, int(k), int(q), int(s)) == (b'FINITE', side, Q, S), 'wrong header')
    z = list(map(int, values))
    check(len(z) == h * (h + side // 2) and 0 <= min(z) <= max(z) <= 8 * S, 'bad table')
    a = [z[i:i + h] for i in range(0, h * h, h)]
    r = [[0] * h] + [z[i:i + h] for i in range(h * h, len(z), h)]
    check(all((a[i][j] == a[j][i] for i in range(h) for j in range(i))), 'asymmetric area')

    def fold(i):
        return min(i, h * 2 - 1 - i)
    cells = [[a[fold(i)][fold(j)] for j in range(2 * h)] for i in range(2 * h)]
    lines = [r[min(i, side - i)] + r[min(i, side - i)][::-1] for i in range(side + 1)]
    mass = sum(map(sum, cells)) + 2 * Q * sum(map(sum, lines))
    tab = Table(cells, lines, mass, Q)
    check(mass == COST[side] and mass < (side**2 - 8) * tab.unit, 'mass check failed')
    return tab


def limits(tab):
    a, r, Q, U = tab.cells, tab.lines, tab.mesh, tab.unit
    h = len(a) // 2
    prefix = [list(accumulate(row, initial=0)) for row in a]

    def line(p, j, flip):
        i = p // Q
        if p % Q or i == 0:
            return sum(r[i + 1][j:j + Q])
        u, v = (r[i][j:j + Q], r[i + 1][j:j + Q])
        if flip:
            u, v = (v, u)
        return sum(v) + min(accumulate((x - y for x, y in zip(u, v)), initial=0))
    for p in range(h - Q // 2 + 1):
        for j in range(h - Q // 2 + 1):
            base = sum((c[j + Q] - c[j] for c in prefix[p:p + Q]))
            yield (base + Q * (line(p, j, True) + line(j, p, False)) - U, p, j)


def quick(path, side):
    tab = table(path, side)
    Q, U = tab.mesh, tab.unit
    count = side**2 - 8
    print('Table SHA-256', DIGEST[side])
    print('Mass', F(tab.mass, U), f'< {count}. Slack', F(count * U - tab.mass, U))
    # Shift the upright grid toward each interior line and its transpose.
    # In the limit only these two lines count twice. See PROOF.md, Section 1.
    lines = [F(sum(row), S * Q) for row in tab.lines[1:-1]]
    check(len(lines) == side - 1 and F(tab.mass, U) + 2 * min(lines) >= side**2,
          'line test failed')
    print('Lightest full line', min(lines), float(min(lines)))
    rows = list(limits(tab))
    v, x, y = min(rows)
    check(v > 0 and len(rows) == (Q * (side - 1) // 2 + 1)**2, 'limit test failed')
    if side == 19:
        # This exact lower bound is stated in the upright-limit lemma.
        check((v, x, y) == (73120705, 3 * Q, 7 * Q), 'unexpected upright limit')
    print(f'{len(rows)} limiting locations. Least excess {v}/{U} at ({x}/{Q}, {y}/{Q}).')
    return tab


# Polygon coordinates below are in units of one density cell.
def clip(p, axis, z, sgn):
    out = []
    if not p:
        return out
    a = p[-1]
    for b in p:
        u = sgn * (a[axis] - z)
        v = sgn * (b[axis] - z)
        if u * v < 0:
            t = u / (u - v)
            out.append(tuple((x + t * (y - x) for x, y in zip(a, b))))
        if v >= 0:
            out.append(b)
        a = b
    return out


def strip(p, axis, i):
    return clip(clip(p, axis, i, 1), axis, i + 1, -1)


def area(p):
    return abs(sum((a[0] * b[1] - a[1] * b[0] for a, b in zip(p, p[1:] + p[:1])), F(0))) / 2


def exact(tab, x, y, u):
    a, r, Q, U = tab.cells, tab.lines, tab.mesh, tab.unit
    N = len(r) - 1
    c = Q * (1 - u * u) / (1 + u * u)
    s = 2 * Q * u / (1 + u * u)
    p = [(x, y + c), (x + s, y), (x + c + s, y + s), (x + c, y + s + c)]
    check(area(p) == Q * Q and 0 < s <= c and (min(x, y) >= 0) and (max(x, y) + c + s < N * Q), 'bad pose')
    area_sum = F(0)
    mass = F(0)
    line_mass = F(0)
    for i in range(floor(x), ceil(x + c + s)):
        block = strip(p, 0, i)
        low, high = (min((y0 for _, y0 in block)), max((y0 for _, y0 in block)))
        for j in range(floor(low), ceil(high)):
            val = area(strip(block, 1, j))
            area_sum += val
            mass += val * a[i][j]
    check(area_sum == Q * Q, 'cell partition failed')
    for ax in (0, 1):
        for j in range(1, N):
            cut = clip(clip(p, ax, j * Q, 1), ax, j * Q, -1)
            if not cut:
                continue
            ends = [z[1 - ax] for z in cut]
            lo, hi = (min(ends), max(ends))
            for k in range(floor(lo), ceil(hi)):
                line_mass += (min(k + 1, hi) - max(lo, k)) * r[j][k]
    return (mass / U - 1, (mass + Q * line_mass) / U - 1)


# Starts in tile units, u = tan(θ/2). Includes the exact 3-4-5 rotation.
HARD = {
    19: [
        ('7/10', '18/5', '1/3'),
        ('8/3', '32/35', '4/21'),
        ('33/34', '49/43', '8/53'),
        ('13/22', '150/19', '4/13'),
        ('131/48', '17/29', '2/7'),
        ('13/23', '31/36', '7/25'),
    ],
    20: [
        ('7/10', '18/5', '1/3'),
        ('4.40378089462', '8.91174425133', '0.085574624307'),
        ('0.500714442070', '0.800964952719', '0.398639681831'),
        ('0.792893178130', '0.500000004443', '0.414213486825'),
        ('1.318249217902', '0.908322461983', '0.188103954407'),
        ('2.95155865', '3.998828875', '0.0257517'),
    ],
    21: [
        ('6.89620095571649', '2.45610294364167', '0.11954940302698'),
        ('6.77171837719393', '0.98932274714146', '0.07366249647198'),
        ('6.76346768843073', '0.98808138683899', '0.08333333279607'),
    ],
}


def stress(tab, side):
    for p in HARD[side]:
        x, y, u = map(F, p)
        _, z = exact(tab, tab.mesh * x, tab.mesh * y, u)
        print('Challenge pose', *p, 'mass minus 1', float(z))
        check(z > 0, 'challenge pose failed')


def spots(tab, exe, cert, side):
    # Reproduce the original seeded tests in twelfths, then convert to cells.
    subcells = tab.mesh // 12
    num = 40 if side == 19 else 96
    rng = Random(side**2 - 8)
    queries = []
    for i in range(num):
        x = rng.randrange(6 * (side - 1) * xp)
        y = rng.randrange(6 * (side - 1) * xp)
        u = rng.randrange(1, up * 41 // 100)
        if i % 4 == 0:
            x = 12 * xp * rng.randrange(side // 2) + rng.randrange(1, 5000)
            u = rng.randrange(1, up >> rng.randrange(6, 36))
        if i % 4 == 1:
            y = xp // subcells * rng.randrange(432 if side == 19 else 230) + rng.randrange(1, 5000)
        t = rng.randrange(3, 17)
        dx = xp >> t
        dy = xp >> t + 1
        du = up >> t + 5
        queries.append((max(x - dx, 0), x + dx, max(y - dy, 0), y + dy, max(u - du, 0), u + du))
        queries.append((x, x, y, y, u, u))
    inp = ''.join((' '.join(map(str, p)) + '\n' for p in queries))
    r = subprocess.run([str(exe), str(cert)], input=inp, text=True, capture_output=True, check=True)
    out = r.stdout.splitlines()[1:]
    check(len(out) == len(queries), 'missing diagnostic output')
    err = 0
    seen = [0, 0]
    count = 0
    for i, (query, result) in enumerate(zip(queries, out)):
        x0, x1, y0, y1, u0, u1 = query
        x, y, u = ((x0 + x1) // 2, (y0 + y1) // 2, (u0 + u1) // 2)
        tests = [(x, y, max(1, u))]
        if i % 2 == 0:
            tests.extend([(x0, y1, max(1, u0)), (x1, y0, u1)])
        ar, first, paired = map(int, result.split())
        for j, bound in enumerate([first, paired]):
            seen[j] += int(bound > -(1 << 61))
        for t, (xx, yy, uu) in enumerate(tests):
            area_excess, z = exact(tab, F(subcells * xx, xp), F(subcells * yy, xp), F(uu, up))
            if t == 0:
                err = max(err, abs(area_excess * tick - ar))
            check(max(first, paired) <= z * tick, 'invalid lower bound')
            check(z > 0, 'underweight test square')
            count += 1
    check(err < 512 * 4096 and min(seen) > 0, 'unexpected diagnostic result')
    print(f'{count} rational placements against {len(out)} boxes. Centre area error below {floor(err) + 1} ticks.')
    print(f'Finite lower bounds from the first-order and paired tests, respectively, {seen[0]} and {seen[1]}.')
