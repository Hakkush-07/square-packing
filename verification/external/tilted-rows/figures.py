"""Render exact layouts in the results pages. Rounding is for display only."""

import argparse
from math import atan, degrees, sqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from layouts import Layout, add
from certificates import QUARTER, require

ASSETS = Path(__file__).resolve().parents[3] / "docs" / "assets"
INK = "#1a354d"
MUTED = "#415970"
FOCUS = "#b32f4e"
COLORS = {
    "grid": ("#e3ecf5", "#7089a2"),
    "cap": ("#ffdc99", "#ad620f"),
    "plus": ("#9bdbcb", "#126d63"),
    "minus": ("#cfc6f7", "#624da1"),
}


def text(x, y, value, size=18, color=INK, weight=500):
    return (f'<text x="{x}" y="{y}" text-anchor="middle" font-size="{size}" '
            f'font-weight="{weight}" fill="{color}">{value}</text>')


def header(width, height, title, description):
    return [f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
            f'viewBox="0 0 {width} {height}" width="{width}" height="{height}" '
            'role="img" aria-labelledby="title desc" font-family="Arial, sans-serif">',
            f'<title id="title">{title}</title>', f'<desc id="desc">{description}</desc>',
            '<rect width="100%" height="100%" fill="white"/>']


def tiles(board, data, name, thick):
    def number(v):
        return (v[0] + v[1]*sqrt(board.M))/board.scale

    angle = degrees(atan(1/board.m))
    items = ['<defs>']
    for key, (fill, stroke) in COLORS.items():
        tilt = {"plus": angle, "minus": -angle}.get(key, 0)
        items.append(f'<rect id="{name}-{key}" x="-.5" y="-.5" width="1" height="1" '
                     f'transform="rotate({tilt:.7f})" fill="{fill}" stroke="{stroke}" '
                     f'stroke-width="{thick}"/>')
    items.append(f'<g id="{name}">')
    for x, y, sign, part in data:
        key = "cap" if part.endswith("cap") else {0: "grid", 1: "plus", -1: "minus"}[sign]
        items.append(f'<use xlink:href="#{name}-{key}" x="{number(x):.6f}" y="{number(y):.6f}"/>')
    items.append('</g></defs>')
    return items


def rectangle(x, y, width, height, color=INK, thickness=1.8):
    return (f'<rect x="{x}" y="{y}" width="{width}" height="{height}" '
            f'fill="none" stroke="{color}" stroke-width="{thickness}"/>')


def boards():
    out = header(1080, 862, "Two ways to join tilted rows",
                 "The left board reflects its second strip. The right board uses a quarter turn. "
                 "The lower panels magnify the highlighted regions. Gold columns are upright.")
    for index, k in enumerate((46, 47)):
        board = Layout(k)
        name = f"board{k}"
        data = list(board.tiles())
        board.audit(data, board.side, board.side)
        out.extend(tiles(board, data, name, 0.057))
        side = k + 43/sqrt(10) - 13
        left = 26 + index*534
        a = 10.2
        top = 61 + (47-k)*a
        base = top + a*side
        center = left + a*side/2
        out.append(text(center, 32, f"k = {k}     ·     {len(data):,} squares", 24, INK, 700))
        out.append(text(center, 54, ["Reflected strip", "Quarter turn"][index], 17, MUTED))
        out.append(f'<use xlink:href="#{name}" transform="translate({left} {base}) scale({a} {-a})"/>')
        out.append(rectangle(left, top, side*a, side*a))
        x0, y0 = 9, 31 + index
        out.append(rectangle(left+a*x0, base-a*(y0+4), a*10, a*4, "white", 4))
        out.append(rectangle(left+a*x0, base-a*(y0+4), a*10, a*4, FOCUS, 2))
        out.append(text(center, 577, ["Overlapping strip boxes", "Separated strip boxes"][index],
                        19, FOCUS, 600))
        out.append(f'<svg x="{center-230}" y="590" width="460" height="184" '
                   'viewBox="0 0 10 4" overflow="hidden">')
        out.append(f'<use xlink:href="#{name}" transform="translate({-x0} {y0+4}) scale(1 -1)"/>')
        out.append('</svg>')
        out.append(rectangle(center-230, 590, 460, 184, FOCUS))
    for left, key, label in [(80, "plus", "Positive tilt"), (330, "minus", "Negative tilt"),
                             (595, "cap", "End columns"), (860, "grid", "Grid")]:
        fill, stroke = COLORS[key]
        out.append(f'<rect x="{left}" y="810" width="22" height="22" '
                   f'fill="{fill}" stroke="{stroke}" stroke-width="1.6"/>')
        out.append(text(left+103, 828, label, 18))
    return "\n".join(out + ["</svg>", ""])


def strip():
    board = Layout(47)
    data = list(board.strip(34, (34, *QUARTER[34])))
    count, _ = board.audit(data, board.w, add(board.num(34), board.h))
    require(count == 448, "length 34 count")
    out = header(1040, 472, "The 34-strip",
                 "Twenty-seven rows of fourteen tilted tiles between two ends of 35 upright tiles.")
    out.extend(tiles(board, data, "strip", 0.038))
    w = 43/sqrt(10)
    a = 28
    out.append(f'<use xlink:href="#strip" transform="translate(36 28) scale({a}) matrix(0 1 1 0 0 0)"/>')
    out.append(rectangle(36, 28, a*(21+w), a*w))
    for x, label, col in [(137, "35 upright", "#86490b"), (520, "27 rows × 14 squares", "#12675d"),
                          (904, "35 upright", "#86490b")]:
        out.append(text(x, 449, label, 22, col, 600))
    return "\n".join(out + ["</svg>", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for file, draw in [("tilted-rows.svg", boards), ("tilted-row-strip.svg", strip)]:
        path = ASSETS / file
        content = draw()
        if args.check:
            if path.read_text() != content:
                raise SystemExit(f"Regenerate {file}")
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
