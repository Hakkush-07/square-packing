"""Draw three 10 by 12 windows in the checked orientation examples."""

import argparse
import json
import math
import runpy
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIGURE = HERE.parents[2] / "docs/assets/orientation-comparison.svg"
COLORS = ("grid", "stack", "first", "second")


def two():
    """Reflect the 1,950-tile packing vertically to give its stacks negative tilt."""
    folder = HERE.parent / "goebel/half-unit"
    recipe = json.loads((folder / "ends.json").read_text())[0]
    _, _, blocks = runpy.run_path(str(folder / "ends.py"))["packing"](recipe)
    for x, y, c, s, w, h in blocks:
        angle = (math.degrees(math.atan2(-s, c)) + 45) % 90 - 45
        for i in range(w):
            for j in range(h):
                u, v = i + .5, j + .5
                yield x + c*u - s*v, 12 - (y + s*u + c*v), int(angle != 0), angle


def three():
    """The rows in families A and C of the illustrated block share a tilt."""
    block = runpy.run_path(str(HERE / "block.py"))["make_block"]
    g, tiles = block(8, Fraction(1, 2))
    scale = math.sqrt(g["b"])
    angles = (0, -math.degrees(math.atan(g["t"])), math.degrees(math.atan(g["s"])))
    for arm, x, u, y, v in tiles:
        i = {"D": 0, "B": 1, "A": 2, "C": 2}[arm]
        yield x + u*scale, y + v*scale - 30, i, angles[i]


def four():
    """Read the first junction in the end wall of the top band."""
    folder = HERE / "four-angle"
    cert = runpy.run_path(str(folder / "verify.py"))
    name, _, _, count = cert["BANDS"][0]
    tick = cert["T"]
    angles = [math.degrees(math.atan2(y, x)) for x, y in cert["AXES"]]
    for x, y, i, _ in cert["decode"](folder / name, count):
        if x < 11*tick and 259*tick < y < 273*tick:
            yield x/tick, y/tick - 260, i, angles[i]


def panel(x0, n, tiles):
    # Include partial tiles that straddle a window edge. Clip only the drawing.
    shapes = []
    angles = {}
    for x, y, i, angle in tiles:
        if not (-1 < x < 11 and -1 < y < 13):
            continue
        if not math.isclose(angles.setdefault(i, angle), angle, abs_tol=1e-10):
            raise ValueError(f"Two orientations share color {i} in panel {n}")
        shapes.append(f'<use xlink:href="#t{n}{i}" x="{x:.6f}" y="{y:.6f}"/>')
    if set(angles) != set(range(n)) or len(set(angles.values())) != n:
        raise ValueError(f"Expected {n} distinct orientations")
    parts = [f'<g transform="translate({x0} 0)">',
             f'<text class="title" x="110" y="37" text-anchor="middle">{n} orientations</text>',
             '<defs>']
    for i, angle in sorted(angles.items()):
        parts.append(f'<rect id="t{n}{i}" class="{COLORS[i]}" x="-.5" y="-.5" '
                     f'width="1" height="1" transform="rotate({angle:.6f})"/>')
    return parts + ['</defs>', '<g transform="translate(0 322) scale(22 -22)" clip-path="url(#window)">',
                    *shapes, '</g>', '<rect class="frame" y="58" width="220" height="264"/>', '</g>']


def render():
    parts = ['''<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink"
     viewBox="0 0 744 389" role="img" aria-labelledby="title desc">
<title id="title">How many different tile orientations meet at the ends of the stacks?</title>
<desc id="desc">Three windows at the same scale. Upright and negatively tilted tiles meet in the first.
The two positive layers in the second window have the same tilt. In the third they differ by about 0.44 degrees.</desc>
<style>
  .paper { fill: #f7fafc }
  text { font: 22px "Helvetica Neue", Arial, sans-serif; fill: #20334b }
  .title { font-size: 24px; font-weight: 600 }
  .grid { fill: #dbe5f1; stroke: #526881 }
  .stack { fill: #ffcf88; stroke: #904810 }
  .first { fill: #68cebb; stroke: #05645b }
  .second { fill: #ac94ec; stroke: #49347b }
  .frame { fill: none; stroke: #364963; stroke-width: 1.5 }
  @media (max-width: 520px) {
    text { font-size: 26px }
    .title { font-size: 27px }
  }
  @media (prefers-color-scheme: dark) {
    .paper { fill: #151d27 }
    text { fill: #e5edf4 }
    .frame { stroke: #b0bdd1 }
  }
</style>
<defs><clipPath id="window"><rect width="10" height="12"/></clipPath></defs>
<rect class="paper" width="744" height="389" rx="10"/>
<g stroke-width=".052">''']
    for j, tiles in enumerate((two(), three(), four())):
        parts.extend(panel(22 + j*240, j + 2, tiles))
    parts.append('</g>')
    for x, color, label in zip((23, 169, 353, 545), COLORS,
                               ("Upright", "Negative tilt", "Positive tilt A", "Positive tilt B")):
        parts.append(f'<rect class="{color}" x="{x}" y="347" width="20" height="20" stroke-width="1.5"/>')
        parts.append(f'<text x="{x+30}" y="364">{label}</text>')
    return "\n".join([*parts, '</svg>', ''])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the drawing without rewriting it")
    args = parser.parse_args()
    svg = render()
    if args.check:
        if FIGURE.read_text(encoding="utf-8") != svg:
            raise SystemExit("Stale orientation comparison. Run figure.py without --check.")
        print("Checked the three orientation windows.")
    else:
        FIGURE.write_text(svg, encoding="utf-8")
