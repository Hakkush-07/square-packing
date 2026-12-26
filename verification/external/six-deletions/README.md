# Six deletions from a square grid

[Results](../../../docs/finite-square-packing.md#six-deletions-from-a-square-grid) · [Paper](../../../papers/six-deletions-from-a-square-grid.pdf) · [Lean theorems](../../../SquarePacking/Finite/SixDeletions.lean) · [Cube transfer](../../../SquarePacking/CubePacking/SevenDeletions.lean)

For integers $a,b\ge14$, a rectangle of width strictly below $a$ and height strictly below $b$ holds at most $ab-7$ independently rotated unit squares. The measure on the full board has mass $ab-6.258339660$. Together with the [side-nine certificate](#side-nine) and the earlier cases $10\le k\le13$ this gives $s(k^2-6)=k$ for every integer $k\ge9$.

## Reproduce the proof

Use Python 3.10 or later, the Z3 Python bindings and a C++17 compiler with signed `__int128` and the undefined-behavior sanitizer. CI uses Python 3.12 with `python3 -m pip install z3-solver==4.15.4.0`. Install the bindings in the interpreter or virtual environment used below. The default compiler is `g++`. Set `CXX` for another compiler. All witnesses are local. Generated checkers and binaries stay in a temporary directory.

Run these commands from the repository root.

```sh
set -o pipefail
dir=verification/external/six-deletions
python3 -IBu "$dir/all.py"
lake build SquarePacking.CubePacking.SevenDeletions
python3 -IBu "$dir/all.py" --inputs | diff -u "$dir/inputs.txt" -
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
lake env lean --run "$dir/Export.lean" --layout | python3 -IBu "$dir/all.py" --check-layout
lake exe checkSixFace
```

The first command after setting `dir` runs the complete external calculation. Require exit status zero and the final `PASS uniform rectangles, four corner obstructions and all finite replays.` The two diffs should have no output. The layout comparison must end with `PASS corrected board, local measures, frozen corners and side-nine data.` The last command checks the separate half-strip input for $s_3(k^3-7)=k$ at $k\ge9$ and also checks the one-plane certificate. The [extension to $k\ge5$](../../../docs/cubic-asymptotics.md#seven-deletions-from-a-cubic-grid) additionally uses the [weighted-plane check](../weighted-planes/README.md) at sides 5–8.

For the uniform result alone run `python3 -IBu "$dir/rules.py"` and `python3 -B "$dir/verify.py" --jobs 4`. The `--quick` option skips tilted placements. The `--inputs` and `--check-layout` modes need only the Python standard library and check data alone.

## Shortened boards

The separate [43- and 58-square certificates](shortened/README.md) give $s(43)\ge6.944$ and $s(58)\ge7.9804$. They reuse the side-nine selector argument with different projection scales and board sizes. Run [both replays and the Lean comparison](../../../docs/verification.md#lower-bounds-for-43-and-58-squares) separately from `all.py` above.

## Side nine

The [line masses](nine/lines.txt) and [directional selectors](nine/selectors.txt) prove **$s(75)=9$**. To check just this board, run the following commands from the repository root.

```sh
python3 -IBu verification/external/six-deletions/rules.py
python3 -IBu verification/external/six-deletions/nine/verify.py --jobs 4 --sanitize
python3 -IBu verification/external/six-deletions/nine/crosscheck.py --jobs 4 --sanitize
```

The line file stores a $181\times180$ array of horizontal segment masses on the twentieth grid. Include its transpose. Each of the 6,513 selector seeds consists of a weight and twelve knot values. Include all eight board symmetries with multiplicity. The line cost is $`65\,522\,775\,876`$ and the 52,104 selectors cost $`9\,281\,277\,632`$. There are no additional point charges. The [driver](nine/verify.py) checks both SHA-256 digests, the symmetries and the costs.

| Replay | Starting boxes after splitting the smallest slopes | Per-tile threshold $T$ | $`75T-74\,804\,053\,508`$ |
| --- | ---: | ---: | ---: |
| [Primary](nine/cover.cpp) | 89,600 | 997,950,000 | 42,196,492 |
| [Cross-check](nine/cross.cpp) | 102,400 | 997,500,000 | 8,446,492 |

Both programs cover $80^2$ center cells and all slopes from zero to one after symmetry reduction. The primary driver reports 38,400 cell and slope pairs before expanding the first slope interval into nine boxes per cell. It expands the selector images in C++, recursively factors each line at its minimum and corrects a floating-point square-root estimate with integer inequalities.

The [second driver](nine/crosscheck.py) expands the images in Python. Its C++ program uses a different slope grid, a stack to factor the lines, integer bisection for square roots and a different choice of signed chord terms. Both share the input data and Python accounting. Either threshold suffices. The second one supplies `Replay.Nine`.

Both implementations sort segments by left endpoint and break ties by right endpoint. This makes the visits reproducible across standard libraries even when the order affects the choice of signed terms. The primary run visits 10,847,758 boxes and the second visits 14,129,306. Each run must finish with `PASS s(75) = 9.` and a summary. An unresolved box fails the run.

For a packing below nine, strict enlargement makes the closed tiles disjoint. A selector pays a tile only when the selector value lies in the tile's projected interval in every direction. A separating direction rules out paying two disjoint tiles. Thus 75 tiles would need more than the available charge. Deleting six squares from the full grid gives the upper bound.

## Uniform rectangle calculation

All weights are integer billionths. [verify.py](verify.py) checks the [hashes](upstream.sha256), decodes 4,549 seeds from [FundedData.lean](upstream/analytical/eighteen/FundedData.lean), reflects the segments and inserts [the refitted corners](upstream/analytical/eighteen/refit.txt). It checks the reflection identities, domination outside depth six and the zero intersection of the two repeated strips.

The horizontal total at $15\times15$ before corrections is $`103\,587\,135\,858`$. The width and height increments are $`4\,263\,215\,232`$ and $`7\,336\,785\,932`$. At the six limiting parallel placements the original surplus is respectively $101,101,109,105,92,74$. Subtracting these amounts on the integer verticals and applying the transpose removes exactly $582$ per wall period. The line at depth $5.8$ retains density at least $`26\,721\,540`$. The resulting period costs $5.8$ in ordinary units.

| Domain | Check |
| --- | --- |
| Axis-parallel tiles | Exact endpoint bounds for the wall and cell-vertex bounds for the side-15 corner in [verify.py](verify.py) |
| Corner, both center coordinates from $0.5$ to $6.8$ | [refit.cpp](upstream/analytical/eighteen/refit.cpp) checks 19,845 positive-tilt roots at threshold $`999\,970\,000`$. The supplement contributes $`32\,000`$ and the two corrections cost at most $`1\,164`$. |
| Wall, $1/512\le t\le1$ | [large.py](large.py) adapts the pinned [check.cpp](upstream/analytical/eighteen/check.cpp) to three periods, a single area boundary and the new initial subdivisions. Each source replacement must match exactly once. |
| Wall, $0<t\le1/512$ | [small.cpp](small.cpp) uses quadratic bounds on the center coordinates, including a joint estimate on integer verticals and separate estimates on two triangles when needed. The lower cuts extend to zero as explained below. |

Here $t$ is the absolute tangent after reducing the angle modulo a quarter turn. Both wall checks run on all $10\times60$ center cells in $[7,8]\times[0.5,6.5]$. A cap estimate covers the remaining heights. The checkers reconstruct the input densities from their segment lists. All acceptance comparisons use integers with directed rounding. Square-root guesses in the earlier code are corrected by integer comparisons. Node counts can vary with the order of equal-key segments.

## Continuous placements

The external proof uses [rules.py](rules.py) and the actual subdivisions together. The script asks Z3 for counterexamples over arbitrary reals with rational coefficients. Each domain must be satisfiable and each counterexample search must return `unsat`. A timeout or an unknown result fails the check. [bounds.hpp](bounds.hpp) checks the rounded endpoints against these inequalities during the corner, large-wall and second side-nine runs. [large.py](large.py) inserts the assertions into temporary copies of the pinned routines. The small-wall checker checks its quadratic bounds directly.

| Step | Arithmetic checked | Lean use |
| --- | --- | --- |
| Placement | `symmetry` checks the scaled tile inequalities and board symmetries. `subdivisions` checks shared cuts, order, pruning and collapsed bands. Both children of each split must pass. | [Reduction](../../../SquarePacking/Finite/SixDeletions/Reduction.lean) chooses the quarter turn, transposes the corner and reflects the wall. |
| Charges on a box | `mixtures` gives the eight nonnegative weights and both diagonal triangulations. Every retained segment contributes at every active vertex. `curvature`, `affine_rails` and `quadratic_rails` check lower bounds between tilt endpoints. | [Interpolation](../../../SquarePacking/Finite/SixDeletions/Interpolation.lean) uses one mixture for the entire sum. A triangle assigns zero weight to one centre vertex at both tilts. |
| Length and area | `chord_and_area` checks both directions, clipping, subdivision into grid intervals and affine interpolation in height. The checkers reconstruct each row from its constant-density pieces. | `Lengths` credits half-open subintervals of the normalized segments. [Trapezoids](../../../SquarePacking/Finite/SixDeletions/Trapezoids.lean) integrates signed widths over disjoint height ranges in the physical or tile frame. Two marginals cost one unit of area by inclusion-exclusion. |
| Integer verticals | `core` splits a central chord according to whether its midpoint is below or above abscissa 7.5. One of lines 7 and 8 is always hit. The check sums the ten depth intervals and bounds both end losses. | `LinesAt` combines this contribution with the other grid intervals. The joint pass excludes *all* integer verticals from its separate line sum. |
| Side-nine selectors | `selectors` checks the two extreme corners, both sectors, all fixed radii and the moving test. The second checker never straddles a knot. [The orbit check](nine/verify.py) verifies reflection and transposition with multiplicity. | [Directions](../../../SquarePacking/Finite/SixDeletions/Directions.lean) proves that bracketing the ends of each affine piece by the same two corners suffices. The cut at the moving normal permits the corners to change. |

**From an accepted box to a Lean input.** Divide each integer vertex sum by $G=10^9$ to obtain charges in billionths. For a segment in a factored row, first clip the true chord to the segment. The clipped lengths add across every grid cut, so reconstructing the row recovers the same charge on elementary intervals. A missed interval can be represented by $(0,0]$. For the area test, interpolate the two signed widths on each retained height interval. This gives the slope and intercept of a `Strip`. Divide the resulting area charge by $G$ to obtain area in square units. The same vertex weights apply to lines and area. At side nine keep each paid selector index once, including inherited credits.

**Zero tilt.** To follow an axis-parallel placement through the first affine bands, order the rails by their intercept and then by slope. Use slope $1/2$ for a centre coordinate equal to $1/2$ and zero elsewhere. This tie-break survives the lower wall cut and selects a child at each split. Only the intercept enters the actual charge. The second cut is checked after multiplication by $t$, including $t=0$. Lines needing a negative reciprocal coefficient are omitted on the first band. On the quadratic wall bands all tests hold at zero as well. The separate axis computations remain independent checks.

**Proof boundary.** The external programs supply real-algebraic witnesses for `Replay.Local` and `Replay.Nine` by covering the domains with accepted boxes. These Lean inputs quantify over placements. The Lean kernel checks the deductions from them. It does not run Z3, verify the C++ source or read a trace of the millions of leaves.

## What Lean proves

- [StrictCover](../../../SquarePacking/Finite/StrictCover.lean) moves centers apart when both board dimensions increase strictly. Closed tiles become disjoint, so line and point mass count at most once. `Selector.intersects_of_projections` uses strict separation to prove that two tiles receiving the same directional selector intersect.
- [Budget](../../../SquarePacking/Finite/SixDeletions/Budget.lean) proves the lower bound of $5.8$ per wall period from six separated tests. It sums the repeated rows and columns with their multiplicities, proves the line increments from four finite sums and derives the mass identity for arbitrary integer dimensions. The sample dimensions in Python serve as regression tests.
- [Layout](../../../SquarePacking/Finite/SixDeletions/Layout.lean) splits the corrected horizontal array into four copies of a nonnegative $68\times68$ corner remainder and two pairs of periodic strips. The interval strip starts at index 60 and the grid-line strip at 61. Inserting ten indices adds one period. This proves the corrected line total at all sizes from the side-14 total and the two period costs.
- [GridMeasure](../../../SquarePacking/Finite/SixDeletions/GridMeasure.lean) spreads each entry uniformly over its tenth. [Views](../../../SquarePacking/Finite/SixDeletions/Views.lean) proves the reflection and transpose identities. The [corner comparison](../../../SquarePacking/Finite/SixDeletions/Corner.lean) loses at most 582 per orientation, even when the opposite refit enters the window. The [wall comparison](../../../SquarePacking/Finite/SixDeletions/Wall.lean) translates only the segments meeting the tile.
- [Assembly](../../../SquarePacking/Finite/SixDeletions/Assembly.lean) adds the inset area measure and all four supplements, counting overlaps with multiplicity. [Cap](../../../SquarePacking/Finite/SixDeletions/Cap.lean) proves the chord comparison and resulting cap area bound. [CapLine](../../../SquarePacking/Finite/SixDeletions/CapLine.lean) derives the required charge from the ten densities on line 58.
- [Coverage](../../../SquarePacking/Finite/SixDeletions/Coverage.lean) classifies each tile, applies the corner loss bound or the wall check, and constructs a normalized covering measure supported on the board. [SixDeletions](../../../SquarePacking/Finite/SixDeletions.lean) deduces the rectangle and square theorems. The [cube corollary](../../../SquarePacking/CubePacking/SevenDeletions.lean) applies the existing [half-strip transfer](../six-face/README.md).

[`Layout.uniform_of_check`](../../../SquarePacking/Finite/SixDeletions/Extension.lean) takes two [finite tests](../../../SquarePacking/Finite/SixDeletions/LayoutCheck.lean) and `PoseChecks` for the corner and wall. [`Replay.uniform`](../../../SquarePacking/Finite/SixDeletions/Interpolation.lean) supplies those pose checks from the algebraic witnesses. The [Lean export](Export.lean) independently decodes the 4,549 seeds, subtracts the repeating strips from the refit and checks nonnegativity. It evaluates both tests. The two budget exports are compared with [inputs.txt](inputs.txt).

The `--check-layout` comparison includes the corrected $141\times140$ array at side 14, the uncorrected $76\times76$ corner window, the $59\times90$ and $91\times58$ wall arrays, all four frozen grids and the $181\times180$ side-nine array. The corner window contains every segment visible below depth 7.55.

The export also expands all 6,513 selector seeds by numbering 24 signed rays. Python transforms the normals directly. Both methods must give the same weight and twelve signed entries for each of the 52,104 images. [`Replay.Nine.certified`](../../../SquarePacking/Finite/SixDeletions/Nine.lean) constructs a `StrictCover` from the second replay. `minimumSide_75` accepts either sufficient threshold. The [cube endpoint](../../../SquarePacking/CubePacking/SevenDeletions.lean) $s_3(722)=9$ uses the same side-nine input and the half-strip check alone.

## Earlier finite inputs

[all.py](all.py) reruns de Winter’s three original checkers, including the full 12–31 range in the last one. The four earlier covering certificates are cited inputs to [`Replay.Nine.finite`](../../../SquarePacking/Finite/SixDeletions/Nine.lean). The driver also checks the shared windows with side 15, the exceptional point charges and the side-13 supplement. The measure cost includes point charges where present. The strict margin is $(k^2-6)$ times the threshold less both costs.

| Side | Per-tile threshold | Measure cost | Selector cost | Strict margin |
| --- | ---: | ---: | ---: | ---: |
| [10](upstream/analytical/ninetyfour/README.md) | 999960000 | 92481790752 | 1507465824 | 6983424 |
| [11](upstream/eleven/README.md) | 1000000000 | 114999519768 | 0 | 480232 |
| [12](upstream/analytical/eighteen/README.md) | 999475000 | 137926833388 | 0 | 716612 |
| [13](upstream/analytical/eighteen/README.md) | 999970000 | 162965845396 | 0 | 29264604 |

## Limits of the corner construction

At sides 6–9, [obstruction.py](obstruction.py) freezes the corner through depths $2.8,3.0,3.9,4.0$ respectively. It checks every rotated arm and each central probe at gaps $0$ and $1/1000$. For every normal grid coordinate it checks inclusion at both endpoints or strict exclusion on the same side for positive gaps. [ProbeLimits](../../../SquarePacking/Finite/SixDeletions/ProbeLimits.lean) proves containment and separation between these endpoints and takes one-sided limits of the clipped lengths. The resulting `ProbeRow.Test` gives the [extension costs](../../../SquarePacking/Finite/SixDeletions/Obstruction.lean) of at least $30.152017938$, $43.892902048$, $58.019461764$ and $75.070849948$. These rule out the specified corner data. The packing questions at sides 6–8 remain open in this argument.

## Sources and licenses

The [shortened boards](shortened/README.md#sources-and-licenses) use Joost de Winter’s December 19 checkers, line arrays and original selectors. Their source notices accompany the two replays.

- [Poojan Vachharajani’s side-14 proof](https://github.com/pj-mathematician/square-packing-proofs/tree/3a9d064145b0b6581220d46845547bed0fd43ee0/s190), [Zenodo](https://doi.org/10.5281/zenodo.25241146) and [issue 1261](https://github.com/jlevy/squares/issues/1261) supply the original line data and the periodic extension idea. The unchanged `FundedData.lean` is read as data under the [Apache 2.0 license](upstream/analytical/eighteen/Apache-2.0.txt).
- [Joost de Winter’s issue 1290](https://github.com/jlevy/squares/issues/1290) and [revision 9547af04](https://github.com/JoostdeWinter/square-packing/tree/9547af042c557afe7f5e7bd24967bef62097a892/lower_bounds_dec16) supply the finite certificates, [interpolation argument](upstream/analytical/eighteen/proof.md), refitted corner and checker. See the [MIT notice](upstream/LICENSE-de-Winter.txt) and [original source notes](https://github.com/JoostdeWinter/square-packing/blob/9547af042c557afe7f5e7bd24967bef62097a892/lower_bounds_dec16/SOURCES.md).
- The search for side nine started from de Winter’s [shortened board](https://github.com/JoostdeWinter/square-packing/tree/9547af042c557afe7f5e7bd24967bef62097a892/lower_bounds_dec16/analytical/shifted/75) for $s(75)\ge8.987$. [cover.cpp](nine/cover.cpp) adapts his [side-ten checker](upstream/analytical/ninetyfour/cover.cpp) under the same [MIT license](upstream/LICENSE-de-Winter.txt). Changes include the board, mesh, slope bands, charges, reconstruction and worker partitioning. The search combined one tenth-grid field and two twentieth-grid fields with weights $0.30,0.35,0.35$. Only the final integers enter verification.
- The selected files in [upstream](upstream/) retain their original code and data. Documentation links for omitted shifted-board material point to the pinned repository. The uniform extension modifies the measure in memory and adapts the large-slope checker in a temporary directory. The new work is described in the paper.
