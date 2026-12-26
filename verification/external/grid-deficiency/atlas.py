"""Reconstruct strict packings at sides 19–25 from a local Squares Project atlas.

The drawing suggests angles and separating axes. A linear program proposes
centers. Only the integer checks in steps/verify.py establish feasibility.
"""

import argparse
import json
import math
import runpy
import struct
from pathlib import Path

from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.spatial import cKDTree

HERE = Path(__file__).resolve().parent
checker = runpy.run_path(str(HERE.parent / "steps/verify.py"))
Q = checker["Q"]


def candidate(k, count, offset, poses):
    """Choose rational axes, then move each center by at most 0.003 per coordinate."""
    centers, slopes, axes = [], [], []
    for i in range(count):
        x, y, step, _, flags = struct.unpack_from("<HHHBB", poses, 16 + 8*(offset + i))
        angle = 0 if flags & 1 else step * math.pi / 131072
        p = round(Q * math.tan(angle/2))
        den = Q*Q + p*p
        c, s = (Q*Q - p*p)/den, 2*Q*p/den
        centers.append((k*x/65535, k*y/65535))
        slopes.append(p)
        axes.append(((c, s), (-s, c)))

    def radius(i, u, v):
        return sum(abs(x*u + y*v) for x, y in axes[i]) / 2

    # Maximize the common clearance from the walls and nearby tiles.
    rows, cols, values, rhs = [], [], [], []

    def constrain(terms, bound):
        for col, value in (*terms, (2*count, 1)):
            rows.append(len(rhs))
            cols.append(col)
            values.append(value)
        rhs.append(bound)

    for i in range(count):
        r = radius(i, 1, 0)
        for j in (2*i, 2*i+1):
            constrain([(j, -1)], -r)
            constrain([(j, 1)], k-r)

    for i, j in sorted(cKDTree(centers).query_pairs(1.5)):
        dx = centers[j][0] - centers[i][0]
        dy = centers[j][1] - centers[i][1]

        def margin(axis):
            u, v = axis
            return abs(dx*u + dy*v) - radius(i, u, v) - radius(j, u, v)

        u, v = max(axes[i] + axes[j], key=margin)
        if dx*u + dy*v < 0:
            u, v = -u, -v
        constrain([(2*i, u), (2*i+1, v), (2*j, -u), (2*j+1, -v)],
                  -radius(i, u, v) - radius(j, u, v))

    matrix = coo_matrix((values, (rows, cols)), shape=(len(rhs), 2*count+1))
    bounds = [(z-.003, z+.003) for xy in centers for z in xy]
    result = linprog([0]*(2*count) + [-1], A_ub=matrix.tocsr(), b_ub=rhs,
                     bounds=bounds + [(0, .0001)], method="highs")
    if not result.success:
        raise ValueError(f"Could not reconstruct {count} tiles: {result.message}")
    return "\n".join(f"{round(Q*result.x[2*i])} {round(Q*result.x[2*i+1])} {p}"
                     for i, p in enumerate(slopes))


def replay(directory, output=None):
    meta = json.loads((directory / "meta.json").read_text(encoding="utf-8"))
    poses = (directory / "poses-325-1024.bin").read_bytes()
    if poses[:4] != b"SQPB" or meta["quantization"] != {
        "angle_steps": 65536, "axis_aligned_flag": 1, "coord_max": 65535,
        "header_bytes": 16, "record_bytes": 8,
    }:
        raise ValueError("Unexpected atlas format")
    cases = {case["n"]: case for case in meta["cases"]}
    figure = runpy.run_path(str(HERE / "figure.py"))
    page = (figure["DOCS"] / "grid-deficiency.md").read_text(encoding="utf-8")
    for k, count, path in figure["certificates"](figure["grids"](page)):
        case = cases[count]
        if case["k"] != k or case["shard"] != 1 or case["grid"]:
            raise ValueError(f"Unexpected atlas entry for {count} tiles")
        data = candidate(k, count, case["offset"], poses)
        checker["verify"](k, count, data)
        # The reusable-corner proof already supplies its own 423-tile witness.
        if output is not None and path.parent == HERE / "data":
            output.mkdir(parents=True, exist_ok=True)
            (output / path.name).write_text(data + "\n", encoding="ascii")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory with meta.json and poses-325-1024.bin")
    parser.add_argument("--output", type=Path, help="write the six new verified certificates here")
    args = parser.parse_args()
    replay(args.directory, args.output)
