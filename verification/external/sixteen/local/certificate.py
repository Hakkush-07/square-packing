"""Compare the Lean case table with the two face-ownership enumerations.

A row consists of five bit sets: available vertices, arrows, single face
assignments, paired face assignments, and grouped edges with their targets.
Only exchanging y and z preserves the normalized repeated pair of edges.
"""
import argparse
import ast
from pathlib import Path

import enum3
from independent import swap

ROOT = Path(__file__).resolve().parents[4]
TABLE = ROOT / "SquarePacking/CubePacking/Sixteen/Table.lean"
SURVIVORS = Path(__file__).resolve().parents[1] / "two/rows.txt"
SINGLES = Path(__file__).with_name("cases.txt")

# The first partition indexes the 22 lists with k=0. The second indexes
# the 32 rows left from the 172 lists with k>0 after the pair searches.
SINGLE_CASES = {
    "twoSides": [0, 1, 2, 5, 8, 9, 14, 17, 18],
    "oneSide": [3, 4, 12, 13],
    "edgeNine": [6, 7, 16, 21],
    "edgeOne": [10, 11],
    "fourArrows": [15, 20],
    "centralUpper": [19],
}
PAIRED_CASES = {
    "centralReach": [20, 23, 26, 28, 31],
    "pairWall": [6, 19, 21, 24, 25, 27, 29],
    "centralWall": [22, 30],
    "fixedPoint": [14],
    "cycle": [3, 15],
    "edgeEight": [0, 1, 2, 9, 10, 11, 12, 13],
    "edgeZero": [5],
    "lastTwo": [4, 16],
    "shortReach": [7, 8, 17, 18],
}

def partition(groups, size):
    result = {}
    for family, indices in groups.items():
        for index in indices:
            if index in result:
                raise ValueError(f"Row {index} occurs twice")
            result[index] = family
    if set(result) != set(range(size)):
        raise ValueError(f"Partition does not cover the {size} rows")
    return result

def mask(indices):
    bits = 0
    for i in indices:
        bits |= 1 << i
    return bits

def encode(row):
    free, arrows, single, pairs, groups, face = row
    assert face == 1
    return (mask(free), mask(arrows), mask(6*e + f for e, f in single),
            mask(6*e + f for e, j, k in pairs for f in (j, k)),
            mask(8*e + v for e, v in groups))

def lean_row(row):
    return "⟨" + ", ".join(hex(bits) for bits in encode(row)) + "⟩"

def single_case_line(index, row):
    free, arrows, faces, pairs, groups, common = row
    assert common == 1 and not pairs
    def relations(items):
        return ",".join(f"{a}:{b}" for a, b in items) or "-"
    return " | ".join([str(index), ",".join(map(str, free)), ",".join(map(str, arrows)),
                       relations(groups), relations(faces)])

def render():
    singles = partition(SINGLE_CASES, 22)
    paired = partition(PAIRED_CASES, 32)
    remaining = {}
    for index, line in enumerate(SURVIVORS.read_text().splitlines()):
        prefix, data = line.split(" ((", 1)
        assert int(prefix.split()[0]) == index
        row = ast.literal_eval("((" + data)
        assert row not in remaining
        remaining[row] = paired[index]
    assert len(remaining) == 32
    entries = []
    single_rows = []
    single_index = 0
    simple_pairs = 0
    for (_, common, k, _), rows in enum3.opts():
        if not common:
            continue
        for row in rows:
            if row[-1] != 1:
                continue
            if k == 0:
                family = singles[single_index]
                single_rows.append(single_case_line(single_index, row))
                single_index += 1
            else:
                family = remaining.pop(row, "initialPair")
                simple_pairs += int(family == "initialPair")
            entries.append(f"  ⟨{lean_row(row)},\n    {lean_row(swap(row))}, .{family}⟩")
    assert single_index == 22 and simple_pairs == 140 and not remaining
    assert len(entries) == 194
    assert single_rows == SINGLES.read_text().splitlines()[1:], "The 22 single-face cases differ"
    head = """module

public import SquarePacking.CubePacking.Sixteen.Incidence

/-! # The common-face case table

Each entry gives a canonical assignment, its image under exchange of y and z,
and the local obstruction used on those assignments. The five masks have the
field order of `Row`. The replay in `local/certificate.py` compares this table
with the incidence enumeration and the explicitly numbered surviving rows.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Sixteen

inductive Obstruction where
  | initialPair | centralReach | pairWall | centralWall | fixedPoint | cycle
  | edgeEight | edgeZero | lastTwo | shortReach
  | twoSides | oneSide | edgeNine | edgeOne | fourArrows | centralUpper
  deriving DecidableEq, Repr

structure Entry where
  row : Row
  reflected : Row
  obstruction : Obstruction

def caseTable : List Entry := [
"""
    return head + ",\n".join(entries) + "]\n\nend SquarePacking.CubePacking.Sixteen\n"

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the Lean table")
    args = parser.parse_args()
    source = render()
    if args.write:
        TABLE.write_text(source)
    elif TABLE.read_text() != source:
        raise SystemExit("The Lean table differs from the geometric case lists")
    print("Matched 194 Lean entries, both views and all obstruction families.")
