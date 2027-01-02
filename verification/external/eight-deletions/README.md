# Eight deletions at sides 19 through 21

[Results](../../../docs/finite-square-packing.md#eight-deletions-from-a-square-grid) · [Proof and rounding analysis](PROOF.md) · [Lean](../../../SquarePacking/Finite/EightDeletions.lean)

For sides 17 and 18 see the [directional selectors and point credits](selectors/README.md). The Lean mass check below reads all five boards.

Each certificate here assigns mass to cells and to segments on integer grid lines. Every tilted unit square receives at least one unit. The whole board has less mass than the number of tiles, which rules out a packing in a smaller square. The ordinary grid gives equality.

| Result | Input | Area entries | Line entries | Mass |
| --- | --- | ---: | ---: | ---: |
| $s(353)=19$ | [cover_k19.txt](cover_k19.txt) | $456^2$ | $9\times456$ | $352.99935047\ldots$ |
| $s(392)=20$ | [cover_k20.txt](cover_k20.txt) | $240^2$ | $10\times240$ | $391.99943505\ldots$ |
| $s(433)=21$ | [cover_k21.txt](cover_k21.txt) | $252^2$ | $10\times252$ | $432.99870001\ldots$ |

## Replay

Run from the repository root with Python 3.10 or later and GCC or Clang with signed 128-bit integers. The Python driver uses the standard library and builds the binaries in a temporary directory.

```sh
dir=verification/external/eight-deletions
python3 -IBu "$dir/verify.py" --all
lake build SquarePacking.Finite.EightDeletions
lake env lean --run "$dir/Check.lean"
```

By default the [driver](verify.py) runs the primary subdivision on all three boards. Use `--side 19`, `--side 20` or `--side 21` to select one. Each board can be checked independently.

- `--all` runs both subdivisions and the rational diagnostics.
- `--alternate` runs the second subdivision alone. It changes the position and angle partitions, changes the split heuristic and deducts sixteen times the primary rounding allowance.
- `--diagnostics` runs sample checks only. It cannot certify continuous coverage.
- `--cc` selects the compiler and `--jobs` sets the worker count. The driver uses OpenMP when available and falls back to a serial build with the same arithmetic traps.

| Side | Run | Initial boxes | Lower bounds evaluated | Unresolved | Least accepted margin in ticks |
| ---: | --- | ---: | ---: | ---: | ---: |
| 19 | Primary | 314,928 | 198,747,289 | 0 | 1,538 |
| 19 | Alternate | 361,584 | 194,730,052 | 0 | 138 |
| 20 | Primary | 388,800 | 113,299,292 | 0 | 18,617 |
| 20 | Alternate | 446,400 | 110,498,548 | 0 | 2,411 |
| 21 | Primary | 470,448 | 111,098,624 | 0 | 437 |
| 21 | Alternate | 540,144 | 108,293,164 | 0 | 4,078 |

The driver checks the exit status, all 9, 10 or 11 columns, the root count, the number of leaves against roots plus splits, and a strictly positive margin after the rounding deduction. Both runs regenerate the subdivision and rely on the **same geometric estimates** in [cover.h](cover.h). The [rational diagnostics](audit.py) test the line constraint, [nearly upright tiles](PROOF.md#the-upright-limit) and difficult placements. With [probe.c](probe.c) they compare exact polygon and chord evaluations against box bounds at 160 placements in 80 boxes for side 19 and 384 placements in 192 boxes for each other board. [Detailed counts and examples](PROOF.md#6-completed-runs-and-conclusion)

## What Lean proves

- Each [area cell](../../../SquarePacking/Finite/EightDeletions.lean#L26) has four images. Each line segment has eight except on the central line at side 20, where reflection fixes the line and leaves four distinct copies. At equal density, the ratio of a full segment’s mass to a full cell’s mass is 48 at side 19 and 24 at sides 20 and 21.
- [Disjoint counting](../../../SquarePacking/Finite/EightDeletions.lean#L99) bounds the total charge by summing disjoint preimages in the unit square and unit interval. [Strict enlargement](../../../SquarePacking/Finite/SevenDeletions/Tilt.lean#L79) makes closed tiles disjoint and lets each tile turn slightly. This handles possible positive mass on a shared edge.
- The [general deduction](../../../SquarePacking/Finite/EightDeletions.lean#L125) gives the results for [353](../../../SquarePacking/Finite/EightDeletions.lean#L141), [392](../../../SquarePacking/Finite/EightDeletions.lean#L150) and [433](../../../SquarePacking/Finite/EightDeletions.lean#L159) from the table mass and [single-tile coverage](../../../SquarePacking/Finite/EightDeletions.lean#L69). [Check.lean](Check.lean) reads the same entries as the C verifier and evaluates the reflected mass. [audit.py](audit.py) independently expands the whole board. The [integer comparisons](PROOF.md#reflections-and-total-mass) give all three margins.
- [verify.c](verify.c) checks coverage for the continuum of placements. [Sections 2–5](PROOF.md#2-domain-checked) explain the geometric inequalities and rounding. These checks supply evidence for explicit inputs to the Lean theorems.

The [combined theorem](../../../SquarePacking/Finite/EightDeletions.lean#L190) uses the five local certificates together with cited results at [13](https://github.com/jlevy/squares/issues/1561), [14](https://github.com/jlevy/squares/issues/1549), [15](https://github.com/jlevy/squares/issues/1486), [16](https://github.com/jlevy/squares/issues/1444), [22](https://github.com/jlevy/squares/issues/1416), [23](https://github.com/jlevy/squares/issues/1405) and [24 onward](https://github.com/jlevy/squares/issues/1399). The five local proofs are independent of these equalities.

## Sources

The area and line method builds on work by Poojan Vachharajani. The verifier adapts [asa.jp’s finite cover](https://github.com/asa20261224/squares-k2-minus-8/tree/c393827610a703c1f017c534c4a9905e49971070) and [de Winter’s faster side-22 checker](https://github.com/JoostdeWinter/square-packing/tree/97b89e9a519832ac046898290b77a35e8565c92a/s476_proof) to the $1/24$ and $1/48$ meshes. [Optimization and credits](PROOF.md#7-discovery-and-provenance) · [asa.jp MIT notice](asa-MIT.txt) · [de Winter MIT notice](Joost-MIT.txt)
