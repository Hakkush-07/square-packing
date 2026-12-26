# Seven deletions from a square grid

[Results](../../../docs/finite-square-packing.md#seven-deletions-from-a-square-grid) · [Paper](../../../papers/seven-deletions-from-a-square-grid.pdf) · [Lean deductions](../../../SquarePacking/Finite/SevenDeletions.lean)

Each calculation treats $n=k^2-7$ unit squares with independent rotations and disjoint interiors. The first four rows exclude a packing at the stated side. The other four exclude every smaller side, with equality attained by deleting seven tiles from the ordinary grid.

| $k$ | $n$ | Result | Field | Additional check | Margin in ticks |
| ---: | ---: | --- | --- | --- | ---: |
| 7 | 42 | $s(42)>6.875$ | [Lines](data/42.txt) | [Disks](data/42.pts) | 1,863,659 |
| 8 | 57 | $s(57)>7.914$ | [Lines](data/57.txt) | [Disks](data/57.pts) | 3,041,841 |
| 9 | 74 | $s(74)>8.9465$ | [Lines](data/74.txt) | [Disks](data/74.pts) | 718,135 |
| 10 | 93 | $s(93)>9.975$ | [Lines and selectors](data/93.txt) | [Contact lemma](../../../SquarePacking/Finite/SevenDeletions/Contact.lean) | 472,509 |
| 11 | 114 | $s(114)=11$ | [Lines and selectors](data/114.txt) | [Neighbors](114/local.cpp) | 461,172 |
| 12 | 137 | $s(137)=12$ | [Lines and selectors](data/137.txt) | [Disks](data/137.pts) and [direct check](137/direct.cpp) | 4,099,036 |
| 13 | 162 | $s(162)=13$ | [Lines and selectors](data/162.txt) | [Disks](data/162.pts) | 4,552,316 |
| 14 | 189 | $s(189)=14$ | [Lines](data/189.txt) | [Second calculation](189/cross.cpp) | 3,070,020 |

## Reproduce the proof

Run from the repository root with Bash, Python 3.10 or later and GCC supporting C++17, OpenMP and signed 128-bit integers. No optimizer or network connection is needed. The runner uses four threads by default. On macOS with Homebrew GCC 15, set `CXX=g++-15`.

```sh
dir=verification/external/seven-deletions
python3 -m pip install z3-solver==4.15.4.0
python3 -IBu "$dir/geometry.py"
bash "$dir/verify.sh"
```

Append a tile count to run one board, for example `bash "$dir/verify.sh" 114`. The argument `small` selects 42, 57, 74 and 93. The [CI workflow](../../../.github/workflows/verify.yml) runs this group and each of the four exact counts separately.

[verify.sh](verify.sh) compiles the checkers in a temporary directory with assertions and signed overflow checks enabled. It compares fresh geometric output against the files in [reference](reference/), sorting to allow for thread scheduling. The [accounting program](check.py) uses the fresh output. Check the exit status and the final `PASS seven deletions` line.

## What the programs verify

The field for $n$ tiles has target $T$ ticks per tile. Each row in [inputs.txt](inputs.txt) gives the count, side numerator and denominator, $T$, the rounded-up field cost $B$, the disk cost $D$ and the residual allowance $E$. The margin is $nT-B-D-E$. Lengths in the data files use $`997\,920\,000`$ ticks per unit. Sections 3 and 4 of the paper specify the reflections, selector conventions and interval bounds.

* [lines.cpp](lines.cpp) checks the nonuniform meshes for 42, 57 and 74 tiles, including the aligned case.
* [93/verify.cpp](93/verify.cpp) integrates shifted projections on a nonuniform mesh at side $399/40$. Every positive tilt must meet the same target. The check rejects any unresolved box.
* [selectors.cpp](selectors.cpp) integrates the shifted projections at side thirteen. [137/verify.cpp](137/verify.cpp) adds two more directions at side twelve. The supplementary direct check reexamines the two exceptional roots using different subdivisions and summation.
* Each `PAY` row records two center indices, a tilt band, a whole-region deficit and three diagnostic coordinates. The accounting uses the deficit bound for the entire region. A disk of radius one length tick covers that region if its center is within half a unit minus one tick of every corner of the center cell. Charge the cost of all eight images with multiplicity.
* [189/verify.cpp](189/verify.cpp) checks side fourteen without repairs. The second program uses a different length scale, initial tilt cut and summation method. Python independently recomputes the mass and the aligned minimum by cumulative sums.
* [114/verify.cpp](114/verify.cpp) and [114/core.hpp](114/core.hpp) bound the side-eleven field on 128,000 roots. For twelve of the twenty exceptional roots, [local.cpp](114/local.cpp) checks the assigned segments and all possible neighbors using [interior.hpp](114/interior.hpp), [neighbors.hpp](114/neighbors.hpp) and [walls.hpp](114/walls.hpp). A local box must be resolved without lowering its target.

### The endpoint for 93 squares

The [field](data/93.txt) has 198 intervals, 99 ordinary rows and 124 shifted rows before symmetry expansion. The shifted rows use rays with parameters $1,2,8$. Their six shifts are followed by densities. Multiply each density by its interval length and count all eight images, even at the middle height. Round up once after adding the ordinary and shifted costs.

The center cuts give 89 intervals in each folded coordinate. The tilt bands have endpoints $0,1/128,1/8,1/4,1/2,1$. The [replay](reference/93.txt) covers $`89^2\cdot5=39\,605`$ regions in $`11\,887\,438`$ boxes with no deficits. No disks are needed. The margin in ticks is

```math
93 \cdot 997\,866\,000 - 92\,801\,065\,491 = 472\,509.
```

The [projection](../../../SquarePacking/Finite/SevenDeletions/Projection.lean) and [perturbation](../../../SquarePacking/Finite/SevenDeletions/Perturbation.lean) lemmas handle contacts at exactly $399/40$. The [endpoint lemma](../../../SquarePacking/Finite/SevenDeletions/Contact.lean) proves that the mass claimed by more than one perturbed tile tends to zero. Its field hypothesis requires zero mass at each fixed value of an oblique projection. In the same module, `Field.diffuse_of_lines` proves this for sums of horizontal and vertical rows whose parameter measures give zero mass to individual points. For an oblique direction the projected value has nonzero slope on each row, so a level contains at most one point of that row.

### Compensation at side eleven

Each `MARK` gives a root, a segment in length ticks, its weight rounded down and the excess guaranteed for a tile reaching it. The checker recomputes the segment weights and examines all eight images. Two requests from centers that could coexist must have disjoint segments. They can reach the same paying tile only if their segments are at distance at most $\sqrt 2$. The resulting graph has 96 vertices, 108 edges and no triangles. The checker also compares the combined deficit on each edge with the larger guaranteed excess.

The remaining eight types yield 64 oriented cells. The program partitions them into 36 groups of diameter below one. For instance, the center cell $(24,30)$ and its transpose have squared diameter at most $2(7/32)^2$. They need only four allowances of 13,604 ticks. The sum over all groups is 2,607,456 ticks, leaving 461,172 of the original 3,068,628 ticks.

## What Lean proves

[Boundary.lean](../../../SquarePacking/Finite/SevenDeletions/Boundary.lean) converts ordinary closed-tile coverage at a nonintegral side into one-sided ownership, assuming zero mass on tilted boundaries. [Charge.lean](../../../SquarePacking/Finite/SevenDeletions/Charge.lean) counts owned points and integrated selectors. [Tilt.lean](../../../SquarePacking/Finite/SevenDeletions/Tilt.lean) constructs disjoint closed tilted tiles from any strict compression. [Compensation.lean](../../../SquarePacking/Finite/SevenDeletions/Compensation.lean) bounds payments from a triangle-free request graph and checks the residual allowance. The [main module](../../../SquarePacking/Finite/SevenDeletions.lean) deduces each bound separately.

[Lines.lean](../../../SquarePacking/Finite/SevenDeletions/Lines.lean) assigns one tag per segment and integrates clipped intervals. `ordinary_claim` identifies zero-shift claims with physical points. Tilted boundaries in the ordinary measures and oblique levels in the shifted fields have zero mass. A disk correction can use a uniform horizontal diameter at the same total cost because every credited disk lies entirely in the tile. These facts give the [row hypotheses](../../../SquarePacking/Finite/SevenDeletions/Rows.lean) from interval bounds.

[Requests.lean](../../../SquarePacking/Finite/SevenDeletions/Requests.lean) constructs the vacant sets, payer choices and group recipients. Its `Table` requires one-tile and two-tile tests and a finite graph. The [local replay](114/local.cpp) checks twelve roots and both slope signs for the neighbor. [check.py](check.py) expands the 96 oriented marks, checks compatibility and pair payments, rules out triangles and matches the 36 residual caps in order.

### Continuous placement checks

[geometry.py](geometry.py) expands 1,823,212 nonzero tagged segments from the eight files. It checks the projection cuts at the axes, prescribed rays and moving normals, interpolation within sectors, signed clipping, the disk and neighbor distance tests, and separation of projections. The [shared rules](../six-deletions/rules.py) check the folded domain, moving centers, subdivision and secant bounds. Z3 must find a nonempty domain and rule out every counterexample over the reals. The C++ programs apply these rules to the actual boxes. Their integer arithmetic, the data decoding and the solver are external to the Lean kernel.

These comparisons use the saved records for the budgets. Run the commands above to repeat the geometric searches.

```sh
dir=verification/external/seven-deletions
lake build SquarePacking.Finite.SevenDeletions
python3 -IBu "$dir/check.py" --inputs | diff -u "$dir/inputs.txt" -
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
```

## Sources and licenses

The calculations build on [Poojan Vachharajani’s line measures](https://github.com/jlevy/squares/issues/1261), [Hakan Karakuş’s six-deletion proof](https://github.com/jlevy/squares/issues/1309) and [Joost de Winter’s December 18 submission](https://github.com/jlevy/squares/issues/1325). De Winter’s [finite data](https://github.com/JoostdeWinter/square-packing/tree/3448143e457743a5b486c3044a58e2d1711e08dc/lower_bounds_dec18) supplied starting fields for the search. His [directional selectors for 58 squares](https://github.com/JoostdeWinter/square-packing/blob/3448143e457743a5b486c3044a58e2d1711e08dc/lower_bounds_dec18/CHARGES.md) motivated the integrated versions.

The geometric programs adapt de Winter’s [refit.cpp](https://github.com/JoostdeWinter/square-packing/blob/9547af042c557afe7f5e7bd24967bef62097a892/lower_bounds_dec16/analytical/eighteen/refit.cpp) with new meshes, shifted selectors, integer bounds and local compensation. See the [MIT notice](LICENSE-de-Winter.txt) and the repository’s [Apache 2.0 license](../../../LICENSE).
