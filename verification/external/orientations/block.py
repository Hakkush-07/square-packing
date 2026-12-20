#!/usr/bin/env python3
"""Exact finite tests for the two-layer block in the three-orientation paper.

Run with Python 3.10+ and no packages. Example: python3 block.py 8 12 16
For rational q, choose gamma=2*atan(1/q), so p=sin(gamma) and c=cos(gamma)
are rational. All coordinates then belong to Q[D], D=sqrt(1+t*t).
The tests cover individual blocks. They do not prove the asymptotic theorem.
"""
from fractions import Fraction as F
from math import ceil, floor, sqrt, lcm
from itertools import product
from collections import defaultdict
import sys


def make_block(q, offset=F(0)):
    """Return parameters and the tile centers as (x0,x1,y0,y1), x=x0+x1*D."""
    if q < 6 or not (0 <= offset < 1):
        raise ValueError("Choose q >= 6 and 0 <= offset < 1")
    t, p = F(2, q*q+1), F(2*q, q*q+1)
    c = 1-t
    a, s, b = 1/c, p/c, 1+t*t
    m, w0 = ceil(1/t), c*ceil(1/t)+6*p
    w, ell = w0 + offset*t, m+1
    M = m*a+4*p
    r = ceil((w0-w+2)/t - M - 4*p - 2*s)
    H, sig, ap, d = M+r+4*p, s-t, a+10*t*t, 1/(a-p*t)
    if not (1 <= r <= m and w0 <= w-2+t*(H+2*s) < w0+t):
        raise ValueError(f"Reset failed at q={q}, offset={offset}")
    tiles = []
    for i in range(m):
        for j in range(m-i):
            x = p+j*c+(c-p)/2
            y = s*p+i*a+j*p+(p+c)/2
            tiles.append(('A', x, 0, y, 0))
        # X=x-ty=w-i*D, Y=y-sx=(i+1)*a at the starting vertex.
        x0 = (w+t*(i+1)*a)/(1-t*s)
        x1 = -i/(1-t*s)
        for j in range(m-i-1):
            jh = F(2*j+1, 2)
            tiles.append(('B', x0, x1+(t*jh-F(1,2))/b,
                          s*x0+(i+1)*a, s*x1+(jh+t/2)/b))
    for i in range(r):
        for j in range(ell-i):
            z = i+p+j*d
            tiles.append(('C', z+(c-p)/2, 0, M+sig*z+i*ap+(p+c)/2, 0))
        for j in range(r-i-1):
            tiles.append(('D', i+F(1,2), 0,
                          M+sig*(i+1)+(i+1)*ap+p+j+F(1,2), 0))
    if len(tiles) != m*m+r*ell:
        raise ArithmeticError("Tile count failed")
    return dict(t=t, p=p, c=c, s=s, b=b, m=m, r=r, w=w, M=M, sig=sig,
                H=H, waste=(w*H+t*H*H/2)/(1-t*s)-len(tiles)), tiles


def verify(q, offset=F(0), expected_rows=None, at_reset=False):
    """Use integer arithmetic after clearing denominators, with exact binning."""
    g, tiles = make_block(q, offset)
    if expected_rows is not None and g['r'] != expected_rows:
        raise ArithmeticError("Unexpected row transition")
    if at_reset and offset*g['t']-2+g['t']*(g['H']+2*g['s']) != 0:
        raise ArithmeticError("Reset did not reach the left endpoint")
    b, c, p, s, t = (g[k] for k in ('b','c','p','s','t'))
    den, num = b.denominator, b.numerator

    def sign(x):
        # Sign of x[0]+x[1]*sqrt(b), including the rational cases.
        u, v = x
        if not v or (u and (u > 0) == (v > 0)):
            return (u > 0)-(u < 0)
        if not u:
            return (v > 0)-(v < 0)
        diff = den*u*u-num*v*v
        return ((diff > 0)-(diff < 0))*(1 if u > 0 else -1)

    def plus(x, y):
        return (x[0]+y[0], x[1]+y[1])

    def minus(x, y):
        return (x[0]-y[0], x[1]-y[1])

    def absolute(x):
        return x if sign(x) >= 0 else (-x[0], -x[1])

    # Coordinates and unit vectors scaled by R. Dot products scaled by R^2*den.
    u = (c, 0, p, 0)
    v = (-p, 0, c, 0)
    bases = {'A': (u,v), 'C': (u,v),
             'B': ((0,1/b,0,-t/b), (0,t/b,0,1/b)),
             'D': ((1,0,0,0), (0,0,1,0))}
    walls = [((-1,0,0,0),0), ((1,0,-t,0),g['w']),
             ((s,0,-1,0),0), ((-s,0,1,0),g['H'])]
    R = 1
    for rec in tiles:
        for value in rec[1:]:
            R = lcm(R, value.denominator)
    for pair in bases.values():
        for vec in pair:
            R = lcm(R, *(z.denominator for z in vec))
    for vec, lim in walls:
        R = lcm(R, lim.denominator, *(z.denominator for z in vec))

    def scale(vec):
        return tuple(z.numerator*(R//z.denominator) for z in vec)

    def dot(x, y):
        aa,bb,cc,dd = x
        ee,ff,gg,hh = y
        return (den*(aa*ee+cc*gg)+num*(bb*ff+dd*hh),
                den*(aa*ff+bb*ee+cc*hh+dd*gg))

    bases = {k:tuple(map(scale,vs)) for k,vs in bases.items()}
    def width(k, axis):
        return plus(*(absolute(dot(z,axis)) for z in bases[k]))

    inside = {}
    for k in bases:
        inside[k] = []
        for vec,lim in walls:
            z = scale(vec)
            limit = (int(2*R*R*den*lim), 0)
            inside[k].append((z, minus(limit, width(k,z))))
    tests = {}
    for k,j in product(bases, repeat=2):
        tests[k,j] = [(z, plus(width(k,z),width(j,z))) for z in bases[k]+bases[j]]

    def cell(u, v):
        # The float only seeds a guess. Both bin endpoints are checked exactly.
        i = floor((u+sqrt(b)*v)/(2*R))
        while sign((u-2*i*R, v)) < 0:
            i -= 1
        while sign((u-2*(i+1)*R, v)) >= 0:
            i += 1
        return i

    checked = 0
    grid = defaultdict(list)
    for idx, (k,*coords) in enumerate(tiles):
        center = scale(coords)
        for axis,bound in inside[k]:
            z = dot(center,axis)
            if sign(minus(bound,plus(z,z))) < 0:
                raise ArithmeticError(f"Tile {idx} of family {k} crosses a wall")
        ix, iy = cell(*center[:2]), cell(*center[2:])
        # Interior intersection forces center distance < sqrt(2) < cell size.
        for dx,dy in product(range(-1,2),repeat=2):
            for j,other,rid in grid.get((ix+dx,iy+dy),()):
                checked += 1
                delta = tuple(x-y for x,y in zip(center,other))
                for axis,bound in tests[k,j]:
                    z = absolute(dot(delta,axis))
                    if sign(minus(plus(z,z),bound)) >= 0:
                        break
                else:
                    raise ArithmeticError(f"Overlap of tiles {idx} ({k}) and {rid} ({j})")
        grid[ix,iy].append((k,center,idx))
    print(f"OK  q={str(q):>5} offset={str(offset):>3}  m={g['m']:4d} r={g['r']:4d}  "
          f"tiles={len(tiles):6d}  nearby pairs={checked:7d}  "
          f"waste/sqrt(m)={float(g['waste'])/sqrt(g['m']):.4f}")
    return len(tiles), checked


def reset_cases(q):
    """Bracket a change in the integer row count, including the exact tie."""
    t, p = F(2, q*q+1), F(2*q, q*q+1)
    c = 1-t
    m = ceil(1/t)
    z = 2/t - m/c - 8*p - 2*p/c
    edge = z % 1
    delta = F(1, 10**10)
    for offset in (edge-delta, edge, edge+delta, 1-delta):
        yield q, offset, floor(z) + int(offset < edge), offset == edge


def cases(args):
    for q in (list(map(F, args)) or [6, 7, 8, F(29, 3), 12, 16, 20]):
        for offset in (F(0), F(1, 2), F(9, 10)):
            yield q, offset, None, False
    if not args:
        for q in (8, F(29, 3), 12):
            yield from reset_cases(q)


if __name__ == "__main__":
    blocks = tiles = pairs = 0
    for q, offset, expected_rows, at_reset in cases(sys.argv[1:]):
        a, b = verify(q, offset, expected_rows, at_reset)
        blocks += 1
        tiles += a
        pairs += b
    print(f"Total: {blocks} blocks, {tiles} tiles, {pairs} nearby pairs.")
