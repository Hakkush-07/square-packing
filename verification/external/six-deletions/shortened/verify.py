"""Replay both of de Winter's integer checkers for each shortened board.

The partition counts and compiler parameters follow the December 19
driver (MIT, see upstream/credits). A partial check must be requested.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from charges import BASE, checked_boards, require


def compare_layout(b, grid, lines, tags):
    def compare(expected, label):
        require(list(map(int, sys.stdin.readline().split())) == expected, (b.n, label))

    compare([b.n, b.k, b.r, b.units, b.cut, len(tags)//8, b.lines,
             b.selectors, b.threshold, b.margin], "Lean budget")
    compare(grid, "grid")
    for i, row in enumerate(lines):
        compare(row, ("line", i))
    for i, tag in enumerate(tags):
        compare(tag, ("selector", i))
    print(f"Matched {sum(map(len, lines))} entries and {len(tags)} images at n={b.n}.")


def roots(b, grid, cross):
    """Count all starting boxes from the centre cuts and slope intervals."""
    half, end = b.units//2, grid[-1]//2
    edges = sorted({half, end} | {x+d for x in grid for d in (-half, half) if half < x+d < end})
    gaps = [y-x for x, y in zip(edges, edges[1:])]
    if not cross:
        return 7*len(gaps)**2
    # Small slopes split some centre intervals into three moving bands.
    early = [1, 8, 16, 24] if b.r == 10 else [1, 8, 16]
    return (10-len(early))*len(gaps)**2 + sum(
        sum(3 if 320*gap > top*b.units else 1 for gap in gaps)**2 for top in early)


def replay(b, grid, tags, args, work, cross):
    name = "selector_cross" if cross else "cover"
    files = [b.folder / "lines.txt", b.folder / "points.txt"]
    if cross:
        images = work / "images.txt"
        with images.open("w", encoding="ascii") as out:
            print(len(tags), file=out)
            for row in tags:
                print(*row, file=out)
        files.append(images)
    else:
        files.insert(1, b.folder / "selectors.txt")
    flags = ["-std=c++17", "-O3", "-UNDEBUG", f"-DBOARD={b.k}", f"-DTILES={b.n}",
             f"-DRESOLUTION={b.r}", f"-DSHORTEN={b.cut}"]
    if args.sanitize:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    exe = work / f"{name}-{b.n}"
    subprocess.run([os.environ.get("CXX", "g++"), *flags,
                    BASE / "upstream" / "src" / (name+".cpp"), "-o", exe], check=True)

    def part(index):
        output = subprocess.check_output([exe, *files, str(index), str(args.jobs)], text=True)
        last = output.splitlines()[-1]
        fields = last.split()
        if cross:
            require(fields[:2] == ["PASS", str(index)] and len(fields) == 9, last)
            count, nodes, leaves, empty, _, cost, margin = map(int, fields[2:])
            require(cost == b.lines + b.selectors and margin == b.margin, last)
            require(2*(leaves + empty) == nodes + count, "incomplete tree")
        else:
            require(output.splitlines()[0] ==
                    f"Lines {b.lines} selectors {b.selectors} points 0 threshold {b.threshold}", last)
            require(last.startswith(f"PASS {b.n} part {index} of {args.jobs} margin {b.margin} roots "),
                    last)
            count, nodes = int(fields[9]), int(fields[11])
        print(name, b.n, last, flush=True)
        return count, nodes

    with ThreadPoolExecutor(args.jobs) as pool:
        counts = list(pool.map(part, range(args.jobs)))
    count = sum(c for c, _ in counts)
    nodes = sum(v for _, v in counts)
    require(count == roots(b, grid, cross) and nodes > 0, "incomplete traversal")
    print(f"Verified {name} n={b.n} roots={count} nodes={nodes}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 4))
    p.add_argument("--sanitize", action="store_true", help="check C++ undefined behaviour")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true", help="provenance and accounting only")
    mode.add_argument("--check-layout", action="store_true", help="compare Lean export on stdin")
    mode.add_argument("--checker", choices=("cover", "cross"), help="run one checker only")
    args = p.parse_args()
    require(1 <= args.jobs <= 64, "choose 1 through 64 workers")
    boards = checked_boards()
    print("Matched 57 edits and seven upstream digests.")
    with tempfile.TemporaryDirectory() as work:
        for b, grid, lines, tags in boards:
            print(f"n={b.n}  cost={b.lines+b.selectors}  T={b.threshold}  margin={b.margin}", flush=True)
            if args.check_layout:
                compare_layout(b, grid, lines, tags)
            elif not args.quick:
                for name in ("cover", "cross"):
                    if args.checker in (None, name):
                        replay(b, grid, tags, args, Path(work), name == "cross")
    if args.check_layout:
        require(sys.stdin.read() == "", "trailing Lean data")
        print("PASS Lean comparison only.")
    elif args.quick:
        print("PASS accounting only.")
    else:
        print("PASS 43 and 58 using", args.checker or "both checkers.")


if __name__ == "__main__":
    main()
