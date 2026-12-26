# Eight deletions at sides 17 and 18

[Results](../../../../docs/finite-square-packing.md#eight-deletions-from-a-square-grid) · [Geometric proof and rounding analysis](PROOF.md) · [Lean](../../../../SquarePacking/Finite/EightDeletions/Selectors.lean) · [Sides 19–21](../README.md)

A directional selector prescribes a value in each projection of the board. A tile claims it if every prescribed value lies in the tile’s corresponding projection. A separating line prevents disjoint tiles from claiming the same selector. We integrate selectors along segments and add a few point masses to cover cells where the integral alone falls short.

Each unit of charge is worth $997920000$ ticks. The costs below include all eight images of each segment and each point, with multiplicity. The last column gives the difference between the target number of tiles times the unit charge and the total cost.

| Result | Field rows | Point records | Field ticks | Point ticks | Total ticks | Margin in ticks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $s(281)=17$ | [1,268](17/cover.txt) | [16](17/credits.txt) | 280,328,265,800 | 50,480,000 | 280,378,745,800 | 36,774,200 |
| $s(316)=18$ | [1,346](18/cover.txt) | [8](18/credits.txt) | 315,310,727,760 | 15,320,000 | 315,326,047,760 | 16,672,240 |

## Replay

Run these commands from the repository root with Python 3.10 or later and a C++17 compiler supporting signed 128-bit integers and POSIX threads. The [script](verify.sh) builds in a temporary directory, keeps assertions enabled and traps signed overflow. The full subdivision uses up to 12 threads and can take several minutes.

```sh
dir=verification/external/eight-deletions
bash "$dir/selectors/verify.sh"
lake build SquarePacking.Finite.EightDeletions
lake env lean --run "$dir/Check.lean"
```

Append `17` or `18` to the shell command to select a board. Each full run must exit successfully, cover five slope bands with zero open boxes and print the corresponding equality.

| Side | Initial boxes | Nodes visited | Unresolved | Selected boxes | Rational comparisons |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 17 | 128,000 | 72,095,531 | 0 | [46](17/exceptions.txt) | 408 |
| 18 | 144,500 | 75,410,157 | 0 | [5](18/exceptions.txt) | 312 |

For a short diagnostic use `bash "$dir/selectors/verify.sh" --diagnostics`. This checks the file hashes and [integer budgets](budget.py), [rechecks selected boxes](recheck.cpp) with the final point credits and [compares rational rotations](crosscheck.py) against the projection definition using [probe.cpp](probe.cpp). The full run also executes [verify.cpp](verify.cpp) over the continuous domain. An optional `python3 -IB "$dir/selectors/corner.py"` compares the shared corner data. Each board passes its own full subdivision independently.

## What Lean proves

- Lean defines [the shifts and projection claims](../../../../SquarePacking/Finite/EightDeletions/Selectors.lean#L58) and proves [the point test](../../../../SquarePacking/Finite/EightDeletions/Selectors.lean#L107). A point within half a unit of every center in a cell lies in every corresponding tile, whatever its angle.
- [Disjoint counting](../../../../SquarePacking/Finite/EightDeletions/Selectors.lean#L161) bounds the sum of the integrated charges by the total cost. Together with [strict enlargement and rotation](../../../../SquarePacking/Finite/SevenDeletions/Tilt.lean#L79) this gives [the general deduction](../../../../SquarePacking/Finite/EightDeletions/Selectors.lean#L184) and the intervals [281–289](../../../../SquarePacking/Finite/EightDeletions/Selectors.lean#L204) and [316–324](../../../../SquarePacking/Finite/EightDeletions/Selectors.lean#L213).
- The theorems take the exact mass and [single-tile coverage](../../../../SquarePacking/Finite/EightDeletions/Selectors.lean#L156) as hypotheses. [Check.lean](../Check.lean) reads the same files and evaluates the masses. The C++ subdivision supplies the coverage check. The [estimates justifying its interval bounds and rounding](PROOF.md#4-horizontal-slices-of-the-claim-set) remain outside Lean.

## Finding the fields

Both tables start from Poojan Vachharajani’s [side-16 table](https://github.com/pj-mathematician/square-packing-proofs/tree/f086496c8a744ba3d31d08ccfaab34cf351f7640/s248/lean/SqPack/H248c0) for [issue 1444](https://github.com/jlevy/squares/issues/1444). It extends the [seven-deletion selectors](https://github.com/jlevy/squares/issues/1333) with different shifts in adjacent quadrants and extra row heights. We kept most of the corners and inserted a horizontal and a vertical strip through the center.

- **Side 17.** Reflect the last half unit of the quarter-board across coordinate 8, changing the shifts along with the row and segment indices. The initial cost was about 281.22137, so adding mass to undercharged tiles alone could never meet the budget.
- **Side 18.** Repeat the unit interval from 7 to 8 to reach coordinate 9. Repeat height indices 141 through 160 in units of $1/20$, halving the central rows before reflection. The initial cost was about 315.31729, but some tiles received less than one unit.

For each board we fixed the shifts and refitted groups of weights near the new strips. The search alternated linear constraints from tile placements with a search for undercharged tiles, including nearly upright tiles near grid lines. We also reduced each weight $w$ in the corner of side 6.05 by $\lfloor240w/10^6\rfloor$ ticks. After rounding the weights, we added points that cover entire exceptional cells across all slopes. The proof uses only the final tables, independently of the optimization and of the side-16 equality.

## Sources

[NOTICE](NOTICE) records the AI-assisted preparation, pinned sources and changes. Vachharajani’s table and Hakan Karakuş’s seven-deletion checker use the [Apache License 2.0](../../../../LICENSE). The checker also builds on Joost de Winter’s work. See the [MIT notice](notices/Joost-de-Winter-MIT.txt).
