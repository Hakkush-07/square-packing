"""Check the grid and threshold tables and the larger packings, and draw the intervals."""

import argparse
import re
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
STEPS = HERE.parent / "steps"
DOCS = HERE.parents[2] / "docs"
FIGURE = DOCS / "assets/grid-deficiency.svg"


def table(text, header):
    block = text[text.index("| " + header + " |"):].split("\n\n", 1)[0]
    for line in block.splitlines()[2:]:
        yield [cell.strip() for cell in line.strip("|").split("|")]


def bounds(cell):
    first, _, last = cell.removesuffix("†").strip("*").partition("–")
    return int(first), int(last or first)


def grids(text):
    rows = {}
    for side, interval, fits, forces in table(text, "Grid side $k$"):
        k = int(side)
        a, b = (int(cell.split("]")[0].lstrip("[")) for cell in (fits, forces))
        lo, hi = k*k - b, k*k - a - 1
        if k != len(rows) + 1 or not 0 <= a < b <= k*k or bounds(interval) != (lo, hi):
            raise ValueError(f"Side {k}: check the counts {a}, {b} and range {interval}")
        rows[k] = (lo, hi, interval.endswith("†"))
    if len(rows) != 26:
        raise ValueError("Expected one row for each side from 1 to 26")
    return rows


def certificates(rows):
    """Atlas reconstructions, including the existing side-21 witness."""
    for k in range(19, 27):
        count = k*k - rows[k][1] - 1
        base = STEPS if count == 423 else HERE
        yield k, count, base / "data" / f"{count}.txt"


def check_packings(rows):
    verify = runpy.run_path(str(STEPS / "verify.py"))["verify"]
    for k in (9, 13, 18):
        count = k*k - rows[k][1] - 1
        base = HERE if k == 9 else STEPS
        verify(k, count, (base / "data" / f"{count}.txt").read_text(encoding="ascii"))
    for k, count, path in certificates(rows):
        verify(k, count, path.read_text(encoding="ascii"))


def check_thresholds(text, rows):
    calculator = runpy.run_path(str(HERE.parent / "interpolation/lower.py"))
    reason = calculator["grid_reason"]
    for k, (lo, hi, flag) in rows.items():
        if k == 1:  # The calculator handles perfect squares separately.
            continue
        if not reason(k, lo) or reason(k, lo+1):
            raise ValueError(f"Side {k}: inconsistent calculator cutoff")
        if flag != (reason(k, lo, reports=False) is None):
            raise ValueError(f"Side {k}: inconsistent report marker")
    starts = []
    marked = set()
    for sides, bound, _ in table(text, "Grid sides"):
        k = int(re.fullmatch(r"\$k\\ge(\d+)\$", sides.removesuffix("†"))[1])
        d = int(re.fullmatch(r"\$c\^\\ast\(k\)\\ge(\d+)\$", bound)[1])
        # Follow every side through the finite exceptions or the point
        # where the independent two-angle test takes over.
        end = calculator["DIRECT"].get(d, len(rows))
        sides_to_check = range(k, end+1)
        if k > end or any(not reason(i, d) for i in sides_to_check) or (d, k) in starts:
            raise ValueError(f"Check the range for {d} deletions from side {k}")
        needs_report = any(not reason(i, d, reports=False) for i in sides_to_check)
        if needs_report != sides.endswith("†"):
            raise ValueError(f"Check the report marker for {d} deletions from side {k}")
        if needs_report:
            marked.add(d)
        starts.append((d, k))
    for d, start, sufficient in table(text, "Deletions $d$ | First $k$ from the floor"):
        d, start = int(d), int(start)
        if not (2*start-2)**3 < 23**3 * d**8 <= (2*start)**3:
            raise ValueError(f"Incorrect floor cutoff for {d} deletions")
        starts.append((d, int(sufficient)))

    seen = []
    for ds, interval, _, _ in table(text, "Deletions $d$ | $K(d)$"):
        lower, upper = bounds(interval)
        for d in map(int, ds.split(",")):
            seen.append(d)
            # A strict packing at k rules out every starting side through k.
            # Even indices with k² <= d must be passed by definition.
            last = max(k for k, (_, hi, _) in rows.items() if hi < d)
            if lower != last + 1 or upper < lower:
                raise ValueError(f"Check K({d}) against the packing at side {last}")
            # A result for more deletions applies at the same side. Extend
            # the resulting tail backwards only one justified row at a time.
            start = min(k for count, k in starts if count >= d)
            while start - 1 in rows and rows[start - 1][0] >= d:
                start -= 1
            if upper != start or any(lo < d for k, (lo, _, _) in rows.items() if k >= start):
                raise ValueError(f"Check the sufficient start for {d} deletions")
            dependency = d in marked or any(
                flag and lo == d for k, (lo, _, flag) in rows.items() if k >= start)
            if dependency != interval.endswith("†"):
                raise ValueError(f"Check the reported inputs for {d} deletions")
    if seen != list(range(1, 14)):
        raise ValueError("Expected deletion counts 1 to 13")


def three_lower_at_most(d, k):
    """Test both terms of the explicit three-orientation lower bound against k."""
    if k < 0 or 20**5 * k**2 < (d+1)**5:
        return False
    # Expand (sqrt(r) - 675)^5 = a + b*sqrt(r), with b positive.
    r = 675**2 + 9525*(d+1)
    a, b = 1, 0
    for _ in range(5):
        a, b = r*b - 675*a, a - 675*b
    gap = 381**5*k - a
    return gap >= 0 and gap**2 >= b*b*r


def check_inverse_bounds(text):
    """Check the four rounded bounds on K(d) using the adjacent integers."""
    counts = []
    for row in table(text, "Deletions $d$ | Quadratic lower bound"):
        d, quadratic, three, lower, upper = (int(cell.replace(",", "")) for cell in row)
        counts.append(d)
        if not 32*(quadratic-1) < (d-1)**2 <= 32*quadratic:
            raise ValueError(f"Check the quadratic lower bound for {d} deletions")
        if three_lower_at_most(d, three-1) or not three_lower_at_most(d, three):
            raise ValueError(f"Check the three-orientation lower bound for {d} deletions")
        if not 25**8 * (lower-1)**3 <= (d+1)**8 < 25**8 * lower**3:
            raise ValueError(f"Check the strict lower bound for {d} deletions")
        a = 19 if d >= 101 else 23
        if not (2*upper-2)**3 < a**3 * d**8 <= (2*upper)**3:
            raise ValueError(f"Check the two-angle upper bound for {d} deletions")
    if counts != [101, 199, 1000, 10000]:
        raise ValueError("Expected four examples including the change at 101 and equality at 199")


def render(rows):
    out = ['''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 446" role="img" aria-labelledby="title desc">
<title id="title">Grid deficiency for sides 1 through 26</title>
<desc id="desc">Dots show exact values and capped vertical lines show intervals. Marked sides use the reported equalities listed in the table.</desc>
<style>
  .paper { fill: #f7fafc }
  text { font: 17px "Helvetica Neue", Arial, sans-serif; fill: #20334b }
  .label { font-weight: 600; font-size: 19px }
  .guide { stroke: #d5e0e8 }
  .range { stroke: #285da2; stroke-width: 3; stroke-linecap: round }
  .exact { fill: #007969 }
  .note { fill: #9e4b08; font-weight: 600 }
  @media (prefers-color-scheme: dark) {
    .paper { fill: #151d27 }
    text { fill: #e5edf4 }
    .guide { stroke: #344154 }
    .range { stroke: #86bafa }
    .exact { fill: #62d5b9 }
    .note { fill: #ffc487 }
  }
</style>
<rect class="paper" width="960" height="446"/>
<text class="label" x="32" y="33">Grid deficiency  c*(k)</text>
<circle class="exact" cx="495" cy="27" r="6"/>
<text x="510" y="33">Exact</text>
<path class="range" d="M596 19v16m-5 0h10m-10-16h10"/>
<text x="612" y="33">Bounds</text>
<text class="note" x="727" y="33">†</text>
<text x="745" y="33">Reported input</text>''']

    def y(value):
        return 365 - 15*value

    for d in range(0, 21, 2):
        out.append(f'<text x="40" y="{y(d)+6}" text-anchor="end">{d}</text>')
        out.append(f'<path class="guide" d="M53 {y(d)}H939"/>')
    for k, (lo, hi, reported) in rows.items():
        x = 70 + (k-1)*34
        if lo == hi:
            out.append(f'<circle class="exact" cx="{x}" cy="{y(lo)}" r="6"/>')
        else:
            out.append(f'<path class="range" d="M{x} {y(lo)}V{y(hi)}'
                       f'M{x-5} {y(lo)}h10M{x-5} {y(hi)}h10"/>')
        out.append(f'<text x="{x}" y="395" text-anchor="middle">{k}</text>')
        if reported:
            out.append(f'<text class="note" x="{x+len(str(k))*5}" y="387">†</text>')
    out += ['<text class="label" x="496" y="430" text-anchor="middle">Grid side k</text>', '</svg>']
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the figure without rewriting it")
    args = parser.parse_args()
    page = (DOCS / "grid-deficiency.md").read_text(encoding="utf-8")
    data = grids(page)
    check_thresholds(page, data)
    check_inverse_bounds(page)
    svg = render(data)
    if args.check:
        check_packings(data)
        if FIGURE.read_text(encoding="utf-8") != svg:
            raise SystemExit("Grid figure is stale. Run figure.py without --check.")
    else:
        FIGURE.write_text(svg, encoding="utf-8")
    print("Checked 26 grid intervals, 13 deletion thresholds, 4 examples of bounds and the deficiency plot.")
