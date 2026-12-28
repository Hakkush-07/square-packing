"""Render the Göbel families, selected comparisons and the table of certified sides."""

import argparse
import csv
import json
import math
import runpy
from collections import Counter
from fractions import Fraction
from pathlib import Path

import ring
from unit_squares import L, P, blocks, compose
from verify import HERE, STAIRS, standard

DOCS = HERE.parents[2] / "docs"
SHOWN = (1102, 1309, 1544)
PALETTE = ("#dbe7ef", "#56bda9", "#afa0df")
GOLD = "#f0b75f"
INK = "#20334b"
D = math.sqrt(.5)  # Horizontal and vertical step along a diamond edge.


def staircase(a, b, side):
    parts = [(side/2, side/2-b*D, D, D, b, b)]
    for i in range(a):
        w = a-i
        for x in (0, side-w):
            for y in (i, side-i-1):
                parts.append((x, y, 1, 0, w, 1))
    return parts


def strip(m, side, *, longer=False):
    """The nominal grid size m stays fixed when the strip gains a diamond."""
    b = 1 + math.isqrt(2*(m-2)**2) + longer
    parts = [(0, 0, 1, 0, 1, 1), (side-1, side-1, 1, 0, 1, 1),
             ((side-b*D+D)/2, (side-b*D-D)/2, D, D, b, 1)]
    for i in range(m-1):
        w = m-1-i
        parts.extend([(side-w, i, 1, 0, w, 1), (0, side-i-1, 1, 0, w, 1)])
    return parts


def layout(cert):
    side = Fraction(cert["side"])
    pieces = [[*(float(Fraction(t)) for t in r[:4]), *r[4:]] for r in cert["rectangles"]]
    return dict(side=f"{float(side):.8f}", angles=cert["angles"], p=pieces)


def four_blocks():
    """Use the certified centres, colouring by block instead of by angle."""
    pieces = []
    angles = set()
    for block, x, y, t in compose(*blocks()):
        angles.add(t)
        if block in ("C", "D"):
            continue  # Draw each regular grid as a single rectangle below.
        c = Fraction(P*P-t*t, P*P+t*t)
        s = Fraction(2*P*t, P*P+t*t)
        u, v = Fraction(x, P) - (c-s)/2, Fraction(y, P) - (s+c)/2
        pieces.append([float(u), float(v), float(c), float(s), 1, 1, "Block " + block])
    side = L/P
    pieces += [[0, 0, 1, 0, 24, 25, "Grids"], [side-15, side-11, 1, 0, 15, 11, "Grids"]]
    assert sum(p[4]*p[5] for p in pieces) == 1309
    return dict(side=f"{side:.6f}", angles=len(angles), p=pieces, blocks=True)


def orientation(piece):
    return round(math.degrees(math.atan2(piece[3], piece[2])) % 90, 6) % 90


def rectangle(piece, color):
    """One SVG group per rectangle, with a single path for its internal grid."""
    x, y, c, s, w, h = piece[:6]
    grid = "".join(f"M{i} 0v{h}" for i in range(1, w))
    grid += "".join(f"M0 {j}h{w}" for j in range(1, h))
    return (f'<g transform="matrix({c:.11g} {s:.11g} {-s:.11g} {c:.11g} {x:.11g} {y:.11g})">'
            f'<rect width="{w}" height="{h}" fill="{color}"/>'
            + (f'<path d="{grid}" fill="none"/>' if grid else "") + '</g>')


def examples():
    """The first two boards share the upright steps, the last two share a core."""
    m = 6
    short, long = m + D, 2 + 7*D
    side = 4 + 4*D
    core = staircase(3, 4, side)
    shifted = [(x, y+1, c, s, w, h) for x, y, c, s, w, h in core]
    layer = [(side-m, 0, 1, 0, m+1, 1), (side, 1, 1, 0, 1, m)]
    assert standard(m) == 38 and short < side < long
    return [
        ("Standard strip", 38, short, strip(m, short), []),
        ("Longer strip", 39, long, strip(m, long, longer=True), []),
        ("Four staircases", 40, side, core, []),
        ("Upright extension", 53, side+1, shifted, layer),
    ]


def families_svg():
    """Keep one unit the same size across all four boards."""
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 390" width="1200" height="390" '
        'role="img" aria-labelledby="title description">',
        '<title id="title">Small Göbel packings at a common scale</title>',
        '<desc id="description">Two strips with six and seven diamonds, four staircases around '
        'a four-by-four diamond block, and the same block extended by thirteen upright squares.</desc>',
        '<rect width="1200" height="390" rx="12" fill="#fff"/>',
        '<path d="M300 20V370 M600 20V370 M900 20V370" stroke="#d5e0e5" stroke-width="2"/>',
        f'<g font-family="Helvetica, Arial, sans-serif" fill="{INK}" text-anchor="middle">']
    scale = 34
    for i, (label, n, side, pieces, layer) in enumerate(examples()):
        assert sum(w*h for *_, w, h in pieces + layer) == n
        half = scale*side/2
        lines += [
            f'<g transform="translate({150+300*i} 0)">',
            f'<text y="39" font-size="25" font-weight="bold">{label}</text>',
            f'<g transform="translate({-half:.6f} {195-half:.6f}) scale({scale})" '
            f'stroke="{INK}" stroke-width=".044">',
            *(rectangle(p, GOLD if p[3] else PALETTE[0]) for p in pieces),
            *(rectangle(p, PALETTE[1]) for p in layer),
            f'<rect width="{side:.11g}" height="{side:.11g}" fill="none" stroke-width=".068"/></g>',
            f'<text y="366" font-size="22"><tspan font-weight="bold">{n} tiles</tspan>'
            f' · side ≈ {side:.3f}</text></g>']
    return "\n".join([*lines, '</g></svg>']) + "\n"


def panel(x0, parts, side, label, value, original, by_block=False):
    def group(piece):
        return piece[6] if by_block else orientation(piece)

    freq = Counter()
    for p in parts:
        freq[group(p)] += p[4]*p[5]
    colors = dict(zip(freq, PALETTE))
    if by_block:
        colors = dict(zip(("Grids", "Block A", "Block B"), PALETTE))
        assert freq == {"Block A": 237, "Block B": 307, "Grids": 765}
    if original:
        colors = {0: PALETTE[0], 45: GOLD}
    yield f'<g transform="translate({x0} 0)">'
    yield f'<text y="49" font-size="26" font-weight="bold">{label}</text>'
    color = INK if original else "#006657"
    yield f'<text x="532" y="49" text-anchor="end" font-size="26" fill="{color}">{value}</text>'
    yield f'<g transform="translate(0 74) scale({532/side})" stroke="{INK}" stroke-width=".042">'
    if by_block:
        yield f'<g transform="translate(0 {side}) scale(1 -1)">'
    for p in parts:
        yield rectangle(p, colors[group(p)])
    if by_block:
        yield '</g>'
    yield f'<rect width="{side}" height="{side}" fill="none" stroke-width="{2*side/532}"/></g>'
    for i, (angle, number) in enumerate(freq.items()):
        x = 179*i if len(freq) == 3 else 255*i
        if by_block:
            legend = f"{angle} · {number}"
        else:
            name = f"{angle:.2f}°" if angle % 1 else f"{angle:.0f}°"
            legend = f"{number} × {name}"
        yield (f'<rect x="{x}" y="632" width="18" height="18" rx="3" fill="{colors[angle]}" '
               f'stroke="{INK}"/><text x="{x+26}" y="649" font-size="19">{legend}</text>')
    yield '</g>'


def comparison_table(data):
    """Maintain the displayed bounds in the results page from the same inputs."""
    path = DOCS / "goebel-packings.md"
    heading = "| ---: | --- | ---: | ---: | ---: | ---: |\n"
    before, rest = path.read_text().split(heading)
    _, after = rest.split("\n\n", 1)
    table = []
    for n, row in sorted(data.items()):
        family_side = row["Family side (rounded)"]
        side = f"{float(family_side):.8f}" if family_side else "—"
        other = row["Other displayed value"].replace("<", "&lt;") or "—"
        table.append(f'| {n:,} | {row["Family"]} | {side} | {other} | '
                     f'{row["Exact upper bound"]} | {row["Orientations"]} |')
    return path, before + heading + "\n".join(table) + "\n\n" + after


def svg(n, row, packing):
    assert packing["side"] == row["Exact upper bound"]
    assert packing["angles"] == int(row["Orientations"])
    side = float(row["Family side (rounded)"])
    if row["Family"] == "Staircase":
        original = staircase(*STAIRS[n], side)
        label = "Göbel square"
    else:
        assert row["Family"] in ("Strip", "Longer strip")
        longer = row["Family"] == "Longer strip"
        m = int(side)
        if longer and standard(m)+1 != n:
            m -= 1  # The longer strip may cross the next integer.
        assert standard(m) + longer == n
        original = strip(m, side, longer=longer)
        label = "Göbel strip"
    assert sum(w*h for *_, w, h in original) == n
    by_block = packing.get("blocks", False)
    if not by_block:
        assert len({orientation(p) for p in packing["p"]}) == packing["angles"]
    key = "Colours on the right distinguish the two blocks and grids." if by_block else "Colours indicate orientation."
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 684" width="1200" height="684" '
        'role="img" aria-labelledby="title description">',
        f'<title id="title">Two packings of {n} unit squares</title>',
        f'<desc id="description">{label} on the left and a smaller square of side {packing["side"]} '
        f'on the right. {key} Each board fills its own frame.</desc>',
        '<rect width="1200" height="684" rx="12" fill="#fff"/>',
        f'<g font-family="Helvetica, Arial, sans-serif" fill="{INK}">',
        '<path d="M600 32V652" stroke="#d5e0e5" stroke-width="2"/>',
        *panel(34, original, side, label, f'≈ {side:.8f}', True),
        *panel(634, packing["p"], float(packing["side"]), f'{n} squares', packing["side"], False, by_block),
        '</g></svg>']
    return "\n".join(lines) + "\n"


def ring_svg():
    """The two boards share a scale and have the same 108 required positions."""
    def value(pair):
        return pair[0]/2 + D*pair[1]

    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 684" width="1200" height="684" '
        'role="img" aria-labelledby="title description">',
        '<title id="title">Changing the outer layer of the 688-square staircase</title>',
        '<desc id="description">Both packings retain the 48 staircase and 60 central rim cells '
        'in teal. The original has 120 gold ring tiles. The smaller board has 100.</desc>',
        '<rect width="1200" height="684" rx="12" fill="#fff"/>',
        '<path d="M600 26V658" stroke="#d5e0e5" stroke-width="2"/>',
        f'<g font-family="Helvetica, Arial, sans-serif" fill="{INK}" text-anchor="middle">']
    for x0, original, side, label in ((300, True, ring.GOBEL, "14 + 9√2"),
                                      (900, False, ring.SIDE, "15 + 8√2")):
        layout = list(ring.tiles(original))
        paths = {color: [] for color in (PALETTE[0], PALETTE[1], GOLD)}
        for x, y, angle, kind in layout:
            color = {"rim": PALETTE[1], "stair": PALETTE[1], "ring": GOLD}.get(kind, PALETTE[0])
            u, v = value(x), value(y)
            if angle:
                paths[color].append(f"M{u:.6f} {v-D:.6f}l{D:.6f} {D:.6f} -{D:.6f} {D:.6f} "
                                    f"-{D:.6f} -{D:.6f}Z")
            else:
                paths[color].append(f"M{u-.5:.6f} {v-.5:.6f}h1v1h-1Z")
        size = value(side)
        half = size*10
        count = sum(t[-1] == "ring" for t in layout)
        lines += [
            f'<g transform="translate({x0} 0)">',
            f'<text y="45" font-size="27" font-weight="bold">{len(layout)} tiles</text>',
            f'<g transform="translate({-half:.6f} {342+half:.6f}) scale(20 -20)" '
            f'stroke="{INK}" stroke-width=".038">',
            *(f'<path fill="{color}" d="{"".join(parts)}"/>' for color, parts in paths.items()),
            f'<rect width="{size:.6f}" height="{size:.6f}" fill="none" stroke-width=".082"/></g>',
            f'<text y="655" font-size="25">Side {label} · {count} in the ring</text></g>']
    return "\n".join([*lines, '</g></svg>']) + "\n"


def half_unit_svg():
    """Enlarge the lower end of the first end layout without moving any tiles."""
    folder = HERE / "half-unit"
    recipe = json.loads((folder / "ends.json").read_text())[0]
    k, h, parts = runpy.run_path(str(folder / "ends.py"))["packing"](recipe)
    assert sum(w*d for *_, w, d in parts) == 1950 and k+h == Fraction("44.64748009")
    side, zoom = float(k+h), float(recipe[3]-1+h)
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
        'width="1200" height="644" viewBox="0 0 1200 644" role="img" aria-labelledby="title desc">',
        '<title id="title">Two bands and a square grid at side 44.64748009</title>',
        '<desc id="desc">The packing holds 1,950 tiles. The enlarged lower left corner '
        'shows how tilted stacks end against upright tiles.</desc>',
        '<defs><clipPath id="corner"><rect width="544" height="544"/></clipPath>',
        f'<g id="layout" stroke="{INK}">']
    for x, y, c, s, w, d in parts:
        color = PALETTE[1] if c*s else GOLD if w == 1 else PALETTE[0]
        lines.append(rectangle((*map(float, (x, y, c, s)), w, d), color))
    lines += [
        '</g></defs><rect width="1200" height="644" rx="12" fill="#fff"/>',
        f'<g font-family="Helvetica, Arial, sans-serif" fill="{INK}" text-anchor="middle" '
        'font-size="27" font-weight="bold">',
        '<text x="300" y="46">1,950 tiles at side 44.64748009</text>',
        '<text x="900" y="46">Lower left corner</text></g>']
    for x, size, stroke in [(28, side, .051), (628, zoom, .025)]:
        scale = 544/size
        lines += [
            f'<g transform="translate({x} 72)"><g clip-path="url(#corner)">',
            f'<use xlink:href="#layout" transform="translate(0 544) scale({scale} {-scale})" '
            f'stroke-width="{stroke}"/></g>',
            f'<rect width="544" height="544" fill="none" stroke="{INK}" stroke-width="2"/></g>']
    span = 544*zoom/side
    lines.append(f'<rect x="28" y="{616-span}" width="{span}" height="{span}" '
                 'fill="none" stroke="#bd4331" stroke-width="4"/></svg>')
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check figures and table without writing")
    args = parser.parse_args()
    with (HERE / "comparison.csv").open(newline="") as f:
        data = {int(row["N"]): row for row in csv.DictReader(f)}
    path, table = comparison_table(data)
    outputs = {path: table, DOCS / "assets" / "goebel-families.svg": families_svg()}
    outputs[DOCS / "assets" / "goebel-ring.svg"] = ring_svg()
    outputs[DOCS / "assets" / "goebel-half-unit.svg"] = half_unit_svg()
    cert = json.loads((HERE / "witnesses.json").read_text())
    for n in SHOWN:
        packing = four_blocks() if n == 1309 else layout(cert[f"n{n}"])
        outputs[DOCS / "assets" / f"goebel-{n}.svg"] = svg(n, data[n], packing)
    for path, content in outputs.items():
        if args.check:
            if path.read_text() != content:
                raise SystemExit(f"Regenerate {path.name} with {Path(__file__).name}")
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
