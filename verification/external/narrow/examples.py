"""Numerical cross-checks and the two illustrations. Uses only Python's standard library."""
import argparse
from math import atan, cos, degrees, hypot, sin, sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PAPER = ROOT / "papers/unit-squares-in-strips-of-width-below-two.tex"
SVG = ROOT / "docs/assets/narrow-strips.svg"
TOL = 1e-10


def bisect(lo, hi, positive):
    for _ in range(60):
        mid = (lo+hi)/2
        if positive(mid):
            hi = mid
        else:
            lo = mid
    return (lo+hi)/2


def slope(n, width):
    if n % 2:
        return 1.0

    def rising(x):
        z = x+1/x
        return 2-width+(n-2)*(1-1/x**2)*((z+1)/sqrt(z*z+2*z)-width/2) > 0

    return bisect(sqrt((n-2)/n), 1, rising)


def height(n, width, x):
    z = x+1/x
    return 2+(2-width)*x+(n-2)*(sqrt(z*z+2*z)-width*z/2)


def threshold(n):
    return bisect(2*sqrt(2)-1, 2, lambda w: height(n, w, slope(n, w)) < n)


def support(theta, a, b):
    c, d = cos(theta), sin(theta)
    return (abs(a*c+b*d)+abs(b*c-a*d))/2


def separated(first, second):
    x, y, angle = first
    u, v, phi = second
    for t in (angle, phi):
        for a, b in ((cos(t), sin(t)), (-sin(t), cos(t))):
            if abs((x-u)*a+(y-v)*b)+TOL >= support(angle, a, b)+support(phi, a, b):
                return True
    return False


def layout(n, width):
    """Place centers from the supporting lines, independently of the height sum."""
    x = slope(n, width)
    h = height(n, width, x)
    assert h < n
    tiles = []
    for i in range(n):
        theta = -atan(x) if 0 < i < n-1 else 0
        radius = support(theta, 1, 0)
        u = width-radius if i % 2 else radius
        if i == 0:
            v = 0.5
        else:
            a, b, phi = tiles[-1]
            m = x if i % 2 else -1/x
            v = b+support(phi, m, 1)+support(theta, m, 1)-m*(u-a)
        assert min(u, width-u, v, h-v) >= radius-TOL
        tile = (u, v, theta)
        assert all(separated(tile, other) for other in tiles)
        tiles.append(tile)
    assert abs(h-v-0.5) < TOL
    return h, tiles


def figures():
    width = 1.91
    tex = [r"\begin{center}"]
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1024 608" width="1024" '
        'height="608" role="img" aria-labelledby="title desc">',
        '<title id="title">Optimal packings at width 1.91</title>',
        '<desc id="desc">Seven and six squares, shown sideways at the same scale. '
        'Blue end squares are upright. Orange lines mark two contacts in each strip.</desc>',
        '<rect width="1024" height="608" fill="white" rx="12"/>',
        '<g font-family="Helvetica, Arial, sans-serif" fill="#20334b">',
    ]
    for row, n in enumerate((7, 6)):
        h, tiles = layout(n, width)
        x = slope(n, width)
        # Swap the two coordinates for a horizontal drawing.
        tex.extend([r"\begin{tikzpicture}[scale=1.60]",
                    fr"\draw[ink,thick] (0,0) rectangle ({h:.7f},{width});"])
        svg.extend([
            f'<g transform="translate(38 {row*296})">',
            f'<text y="46" font-size="27" font-weight="bold">{n} squares</text>',
            f'<text x="948" y="46" text-anchor="end" font-size="24">'
            f'Height ≈ {h:.5f}     ·     Tilt {degrees(atan(x)):.2f}°</text>',
            '<g transform="translate(0 284) scale(114 -114)" stroke-width=".018">',
            f'<rect width="{h:.7f}" height="{width}" stroke="#20334b" fill="none"/>',
            f'<path d="M{h+0.12:.7f} 0h.14m-.07 0V{width}m-.07 0h.14" '
            'stroke="#7b919f" fill="none" stroke-width=".014"/>',
            f'<text x="{h+0.32:.7f}" y="-.90" transform="scale(1 -1)" font-size=".18">'
            f'Width {width}</text>',
        ])
        for u, v, theta in tiles:
            color = "sea" if theta else "ink"
            angle = -degrees(theta) if theta else 0
            ink, fill = ("#26766b", "#d8eee7") if theta else ("#20334b", "#dce7f0")
            tex.append(fr"\stripunit{{{v:.7f}}}{{{u:.7f}}}{{{angle:.7f}}}{{{color}}}")
            svg.append(f'<rect x="-.5" y="-.5" width="1" height="1" stroke="{ink}" '
                       f'fill="{fill}" transform="translate({v:.7f} {u:.7f}) rotate({angle:.7f})"/>')
        for i, m in ((1, -1/x), (2, x)):
            u, v, _ = tiles[i]
            scale = 1/hypot(1, m)
            v += scale/2
            u += m*scale/2
            left = f"{v-0.41*m*scale:.7f},{u+0.41*scale:.7f}"
            right = f"{v+0.41*m*scale:.7f},{u-0.41*scale:.7f}"
            tex.append(fr"\draw[brick,very thick] ({left})--({right});")
            svg.append(f'<path d="M{left}L{right}" stroke="#bd570e" stroke-width=".036"/>')
        tex.extend([fr"\node[anchor=east,font=\small] at (-.15,0.955) {{$n={n}$}};",
                    r"\end{tikzpicture}" + (r"\par\smallskip" if not row else "")])
        svg.append("</g></g>")
    tex.append(r"\end{center}")
    svg.append("</g></svg>")
    return "\n".join(tex), "\n".join(svg)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true", help="Update the SVG and the two TikZ pictures")
    args = parser.parse_args()
    for n in range(3, 61):
        cut = threshold(n)
        if n <= 12:
            print(f"n = {n:2d}   threshold ≈ {cut:.9f}")
        odd_cut = 2*sqrt(2)-1+(3-2*sqrt(2))/(n-1)
        if n % 2:
            assert abs(cut-odd_cut) < TOL
        else:
            assert 2*sqrt(2)-1 < cut < odd_cut
        for width in (cut+1e-6, (cut+2)/2, 1.99999):
            layout(n, width)
    print("PASS 174 numerical packing checks, n = 3 through 60")
    tex, svg = figures()
    paper = PAPER.read_text(encoding="utf-8")
    if args.write:
        start = paper.index("% Begin strip diagrams\n")+len("% Begin strip diagrams\n")
        stop = paper.index("% End strip diagrams", start)
        PAPER.write_text(paper[:start]+tex+"\n"+paper[stop:], encoding="utf-8")
        SVG.write_text(svg, encoding="utf-8")
    elif tex not in paper or svg != SVG.read_text(encoding="utf-8"):
        raise SystemExit("Rebuild the strip diagrams with --write")
    else:
        print("PASS paper and results page diagrams")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
