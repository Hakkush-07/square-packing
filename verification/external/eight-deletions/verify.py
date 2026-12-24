#!/usr/bin/env python3
"""Check the area and line certificates for sides 19 through 21 with integer arithmetic."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import MESH, check, quick, root, spots, stress


def build(cc, source, output, jobs, side, alternate=False):
    checks = "undefined,bounds" if alternate else "signed-integer-overflow,shift"
    flags = [cc, "-std=gnu11", "-O3", f"-DBOARD={side}", f"-DALTERNATE={int(alternate)}",
             "-fsanitize=" + checks,
             "-fsanitize-undefined-trap-on-error", str(source), "-o", str(output)]
    if jobs > 1:
        omp = subprocess.run(flags + ["-fopenmp"], capture_output=True)
        if omp.returncode == 0:
            print(f"OpenMP workers {jobs}")
            return
        print("OpenMP unavailable. Using the serial build with the same traps.")
    subprocess.run(flags, check=True)


def verify(work, cc, jobs, side, cert, alternate):
    mode = "alternate" if alternate else "primary"
    binary = work / mode
    print(f"Starting {mode} subdivision.")
    build(cc, root / "verify.c", binary, jobs, side, alternate)
    env = dict(os.environ, OMP_NUM_THREADS=str(jobs), OMP_WAIT_POLICY="PASSIVE")
    start = time.monotonic()
    with subprocess.Popen([str(binary), str(cert)], stdout=subprocess.PIPE,
                          text=True, env=env) as process:
        lines = []
        for line in process.stdout:
            print(line, end="", flush=True)
            lines.append(line.strip())
        check(process.wait() == 0, f"{mode} verification failed")

    nj = 9 if side == 19 else (side + 1) // 2
    columns = [line.split()[1] for line in lines if line.startswith("column")]
    check(columns == [f"{i}/{nj}" for i in range(1, nj + 1)], f"{mode} incomplete columns")
    summary = lines[-2].split()
    check(summary[::2] == ["roots", "splits", "first", "paired", "outside", "open", "minimum"],
          "missing subdivision summary")
    roots, splits, first, paired, outside, unresolved, margin = map(int, summary[1::2])
    check(roots == (31 if alternate else 27) * (12 * nj)**2, "wrong number of roots")
    check(roots + splits == first + paired + outside, "incomplete subdivision")
    check(unresolved == 0 and margin > 0, "uncertified boxes")
    check(lines[-1] == f"PASS: s({side**2 - 8}) = {side}", "missing termination message")
    print(f"{mode} finished in {time.monotonic() - start:.2f} s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1),
                        help="OpenMP workers, if supported")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"), help="GCC or Clang executable")
    parser.add_argument("--side", type=int, choices=tuple(MESH), help="check just one board (default all)")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--alternate", action="store_true", help="second subdivision only")
    group.add_argument("--diagnostics", action="store_true", help="exact spot checks only")
    group.add_argument("--all", action="store_true", help="both subdivisions and spot checks")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    cc = shutil.which(args.cc)
    if cc is None:
        parser.error("C compiler missing. Install GCC or Clang, or pass --cc.")
    print("Compiler", subprocess.check_output([cc, "--version"], text=True).splitlines()[0])
    for side in MESH if args.side is None else (args.side,):
        check_board(side, args, cc)


def check_board(side, args, cc):
    cert = root / f"cover_k{side}.txt"
    print(f"Side {side}, {side**2 - 8} tiles")
    table = quick(cert, side)
    stress(table, side)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        if not args.alternate and not args.diagnostics:
            verify(work, cc, args.jobs, side, cert, alternate=False)
        if args.alternate or args.all:
            verify(work, cc, args.jobs, side, cert, alternate=True)
        if args.diagnostics or args.all:
            probe = work / "probe"
            build(cc, root / "probe.c", probe, 1, side)
            spots(table, probe, cert, side)
            print("Rational placement diagnostics passed.")
    if args.diagnostics:
        print("Spot checks only. Omit --diagnostics for the full subdivision.")
    else:
        print(f"PASS: s({side**2 - 8}) = {side}")


if __name__ == "__main__":
    main()
