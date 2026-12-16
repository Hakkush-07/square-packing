# Six deletions from a square grid

[Results](../../../results/square-packing.md#six-deletions-from-a-square-grid) · [Paper](../../../papers/six-deletions-from-a-square-grid.pdf) · [Lean theorems](../../../SquarePacking/Finite/SixDeletions.lean) · [Cube transfer](../../../SquarePacking/CubePacking/SevenDeletions.lean)

For integers $a,b\ge14$, a rectangle of width strictly below $a$ and height strictly below $b$ holds at most $ab-7$ independently rotated unit squares. The measure on the full board has mass $ab-6.258339660$. Together with the [side-nine certificate](#side-nine) and the earlier cases $10\le k\le13$ this gives $s(k^2-6)=k$ for every integer $k\ge9$.

## Reproduce the proof

Use Python 3.10 or later and a C++17 compiler with signed `__int128` and the undefined-behavior sanitizer. The default compiler is `g++`. Set `CXX` to the path of a compatible compiler if needed. All data are local and the binaries and generated wall checker live in a temporary directory.

Run these commands from the repository root.

```sh
set -o pipefail
dir=verification/external/six-deletions
python3 -IBu "$dir/all.py"
lake build SquarePacking.CubePacking.SevenDeletions
python3 -IBu "$dir/all.py" --inputs | diff -u "$dir/inputs.txt" -
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
lake exe checkSixFace
```

The first command after setting `dir` runs the complete external calculation. Require exit status zero and the final `PASS uniform rectangles, four corner obstructions and all finite replays.` The two comparisons should have no output. The last command checks the separate half-strip input for $s_3(k^3-7)=k$ at $k\ge9$ and also checks the one-plane certificate. The [extension to $k\ge5$](../../../results/cubic-asymptotics.md#seven-deletions-from-a-cubic-grid) additionally uses the [weighted-plane check](../weighted-planes/README.md) at sides 5–8.

For the uniform theorem alone run `python3 -B "$dir/verify.py" --jobs 4`. The `--quick` option skips all tilted poses. Neither that option nor `all.py --inputs` is a proof run.

## Side nine

The [line masses](nine/lines.txt) and [directional selectors](nine/selectors.txt) prove **$s(75)=9$**. To check just this board, run both commands from the repository root.

```sh
python3 -IBu verification/external/six-deletions/nine/verify.py --jobs 4 --sanitize
python3 -IBu verification/external/six-deletions/nine/crosscheck.py --jobs 4 --sanitize
```

The line file stores a $181\times180$ array of horizontal segment masses on the twentieth grid. Include its transpose. Each of the 6,513 selector seeds consists of a weight and twelve knot values. Include all eight board symmetries with multiplicity. The line cost is $65\,522\,775\,876$ and the 52,104 selectors cost $9\,281\,277\,632$. There are no additional point charges. The [driver](nine/verify.py) checks both SHA-256 digests, the symmetries and the costs.

| Replay | Starting boxes after splitting the smallest slopes | Per-tile threshold $T$ | $75T-74\,804\,053\,508$ |
| --- | ---: | ---: | ---: |
| [Primary](nine/cover.cpp) | 89,600 | 997,950,000 | 42,196,492 |
| [Cross-check](nine/cross.cpp) | 102,400 | 997,500,000 | 8,446,492 |

Both programs cover $80^2$ center cells and all slopes from zero to one after symmetry reduction. The primary driver reports 38,400 cell and slope pairs before expanding the first slope interval into nine boxes per cell. It expands the selector images in C++, recursively factors each line at its minimum and corrects a floating-point square-root estimate with integer inequalities.

The [second driver](nine/crosscheck.py) expands the images in Python. Its C++ program uses a different slope grid, a stack to factor the lines, integer bisection for square roots and a different choice of signed chord terms. Both share the input data, mathematical argument and Python accounting. Either threshold suffices.

Both implementations sort segments by left endpoint and break ties by right endpoint. This makes the visits reproducible across standard libraries even when the order affects the choice of signed terms. The primary run visits 10,847,758 boxes and the second visits 14,129,306. Each run must finish with `PASS s(75) = 9.` and a summary. An unresolved box fails the run.

For a packing below nine, strict enlargement makes the closed tiles disjoint. A selector pays a tile only when the selector value lies in the tile's projected interval in every direction. A separating direction rules out paying two disjoint tiles. Thus 75 tiles would need more than the available charge. Deleting six squares from the full grid gives the upper bound.

## Uniform rectangle calculation

All weights are integer billionths. [verify.py](verify.py) checks the [hashes](upstream.sha256), decodes 4,549 seeds from [FundedData.lean](upstream/analytical/eighteen/FundedData.lean), reflects the segments and inserts [the refitted corners](upstream/analytical/eighteen/refit.txt). It checks the reflection identities, domination outside depth six and the zero intersection of the two repeated strips.

The horizontal total at $15\times15$ before corrections is $103\,587\,135\,858$. The width and height increments are $4\,263\,215\,232$ and $7\,336\,785\,932$. At the six limiting parallel placements the original surplus is respectively $101,101,109,105,92,74$. Subtracting these amounts on the integer verticals and applying the transpose removes exactly $582$ per wall period. The line at depth $5.8$ retains density at least $26\,721\,540$. The resulting period costs $5.8$ in ordinary units.

| Domain | Check |
| --- | --- |
| Axis-parallel tiles | Exact endpoint bounds for the wall and cell-vertex bounds for the side-15 corner in [verify.py](verify.py) |
| Corner, both center coordinates from $0.5$ to $6.8$ | [refit.cpp](upstream/analytical/eighteen/refit.cpp) checks 19,845 positive-tilt roots at threshold $999\,970\,000$. The supplement contributes $32\,000$ and the two corrections cost at most $1\,164$. |
| Wall, $1/512\le t\le1$ | [large.py](large.py) adapts the pinned [check.cpp](upstream/analytical/eighteen/check.cpp) to three periods, a single area boundary and the new initial subdivisions. Each source replacement must match exactly once. |
| Wall, $0<t\le1/512$ | [small.cpp](small.cpp) uses quadratic bounds on the center coordinates, including a joint estimate on integer verticals and separate estimates on two triangles when needed. Zero is an interpolation endpoint only. |

Here $t$ is the absolute tangent after reducing the angle modulo a quarter turn. Both wall checks run on all $10\times60$ center cells in $[7,8]\times[0.5,6.5]$. A cap estimate covers the remaining heights. The checkers reconstruct the input densities from their segment lists. All acceptance comparisons use integers with directed rounding. Square-root guesses in the earlier code are corrected by integer comparisons. Node counts can vary with the order of equal-key segments.

## What Lean proves

- [StrictCover](../../../SquarePacking/Finite/StrictCover.lean) moves centers apart when both board dimensions increase strictly. Closed tiles become disjoint, so line and point mass count at most once. `Selector.intersects_of_projections` uses strict separation to prove that two tiles receiving the same directional selector intersect.
- [Budget](../../../SquarePacking/Finite/SixDeletions/Budget.lean) proves the lower bound of $5.8$ per wall period from six separated tests. It sums the repeated rows and columns with their multiplicities, proves the line increments from four finite sums and derives the mass identity for arbitrary integer dimensions. The sample dimensions in Python serve as regression tests.
- [Assembly](../../../SquarePacking/Finite/SixDeletions/Assembly.lean) adds the inset area measure and all four supplements, counting overlaps with multiplicity. [Cap](../../../SquarePacking/Finite/SixDeletions/Cap.lean) proves the chord comparison and resulting cap area bound.
- [Coverage](../../../SquarePacking/Finite/SixDeletions/Coverage.lean) classifies each tile, applies the corner loss bound or the wall check, and constructs a normalized covering measure supported on the board. [SixDeletions](../../../SquarePacking/Finite/SixDeletions.lean) deduces the rectangle and square theorems. The [cube corollary](../../../SquarePacking/CubePacking/SevenDeletions.lean) applies the existing [half-strip transfer](../six-face/README.md).

`Uniform` names the hypotheses on the reference measures, the corrected lines and their local comparisons. The [paper](../../../papers/six-deletions-from-a-square-grid.pdf) explains how the array construction gives the fixed ends and local comparisons and why the interpolation tests cover continua of poses. These identifications and the implementation of the external checks are outside Lean. The [Lean export](Export.lean) independently decodes the 4,549 seeds by adding mass to each segment directly. It checks the four array sums, corner changes, six parallel surpluses and minimum cap density. Its output and the Python output are compared with [inputs.txt](inputs.txt). Passing the comparison alone does not establish a geometric hypothesis.

The export also reads the side-nine files and sums the two orientations and all eight images per seed. `minimumSide_75` accepts `nine.Certified` or `nineCross.Certified`. Each hypothesis supplies a `StrictCover` at the corresponding threshold with the two stated costs. Lean checks both strict inequalities. The interpretation of the integer data, the reduction to finitely many directions and the coverage of all positions and tilts use the paper and external checkers. The [cube endpoint](../../../SquarePacking/CubePacking/SevenDeletions.lean) $s_3(722)=9$ uses the same side-nine input and the half-strip check alone.

## Earlier finite inputs

[all.py](all.py) replays the three original checkers, including the full 12–31 range in the last one. Together with either side-nine check, the four rows below supply `FiniteChecks`. The required strict inequality is that the sum of the two costs be less than $(k^2-6)$ times the threshold. At side 10 a selector can charge any tile in a specified pairwise intersecting family.

| Side | Per-tile threshold | Measure cost | Selector cost | Strict margin |
| --- | ---: | ---: | ---: | ---: |
| [10](upstream/analytical/ninetyfour/README.md) | 999960000 | 92481790752 | 1507465824 | 6983424 |
| [11](upstream/eleven/README.md) | 1000000000 | 114999519768 | 0 | 480232 |
| [12](upstream/analytical/eighteen/README.md) | 999475000 | 137926833388 | 0 | 716612 |
| [13](upstream/analytical/eighteen/README.md) | 999970000 | 162965845396 | 0 | 29264604 |

## Limits of the corner construction

[obstruction.py](obstruction.py) keeps the prescribed corner pieces through depths $2.8,3.0,3.9,4.0$ at sides $6,7,8,9$ respectively. It checks strict separation of the test tiles by comparing affine coordinates for sufficiently small positive gaps and computes the one-sided limiting deficits. Every nonnegative extension costs at least $30.152017938$, $43.892902048$, $58.019461764$ or $75.070849948$ respectively. The [Lean proof](../../../SquarePacking/Finite/SixDeletions/Obstruction.lean) takes the probe placements and their one-sided limiting deficits as inputs, sums the added mass on disjoint tiles, passes to the limit and checks all four strict comparisons. This rules out those four choices of fixed corner data. The side-nine certificate reoptimizes the line weights across the board and adds directional selectors. The packing questions at sides 6–8 remain open in this argument.

## Sources and licenses

- [Poojan Vachharajani’s side-14 proof](https://github.com/pj-mathematician/square-packing-proofs/tree/3a9d064145b0b6581220d46845547bed0fd43ee0/s190), [Zenodo](https://doi.org/10.5281/zenodo.25241146) and [issue 1261](https://github.com/jlevy/squares/issues/1261) supply the original line data and the periodic extension idea. The unchanged `FundedData.lean` is read as data under the [Apache 2.0 license](upstream/analytical/eighteen/Apache-2.0.txt).
- [Joost de Winter’s issue 1290](https://github.com/jlevy/squares/issues/1290) and [revision 9547af04](https://github.com/JoostdeWinter/square-packing/tree/9547af042c557afe7f5e7bd24967bef62097a892/lower_bounds_dec16) supply the finite certificates, [interpolation argument](upstream/analytical/eighteen/proof.md), refitted corner and checker. See the [MIT notice](upstream/LICENSE-de-Winter.txt) and [original source notes](https://github.com/JoostdeWinter/square-packing/blob/9547af042c557afe7f5e7bd24967bef62097a892/lower_bounds_dec16/SOURCES.md).
- The search for side nine started from de Winter’s [shortened board](https://github.com/JoostdeWinter/square-packing/tree/9547af042c557afe7f5e7bd24967bef62097a892/lower_bounds_dec16/analytical/shifted/75) for $s(75)\ge8.987$. [cover.cpp](nine/cover.cpp) adapts his [side-ten checker](upstream/analytical/ninetyfour/cover.cpp) under the same [MIT license](upstream/LICENSE-de-Winter.txt). Changes include the board, mesh, slope bands, charges, reconstruction and worker partitioning. The search combined one tenth-grid field and two twentieth-grid fields with weights $0.30,0.35,0.35$. Only the final integers enter verification.
- The selected files in [upstream](upstream/) retain their original code and data. Documentation links for omitted shifted-board material point to the pinned repository. The uniform extension modifies the measure in memory and adapts the large-slope checker in a temporary directory. The new work is described in the paper.
