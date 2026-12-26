# Verifying the results

[Project overview](../README.md) · [Lean library](lean.md) · [Lean proofs](#lean-proofs) · [External computation](#external-computation) · [Continuous integration](../.github/workflows/verify.yml)

## Proof coverage

Each verification note applies to the claim beside it. Two results in the same paper can rely on different arguments. The [projects guide](projects.md) traces cited results, data and code to their sources.

| Description | What establishes the claim |
| --- | --- |
| **Lean** | Lean proves the full stated claim. For a conditional claim, the note specifies the input. |
| **Lean + computation** | Lean proves a deduction. Separate programs check the required inputs, such as geometric inequalities or finite certificates. |
| **Partial Lean** | Lean proves parts of the argument. A mathematical step still relies on a written argument or remains open. The note identifies that step. |
| **Manuscript** | The proof is given in writing. |
| **Computation** | A standalone calculation or exhaustive check establishes the stated result. |

When a proof invokes a **cited theorem**, the note identifies the source and the step it supplies. For example, the [eight-deletion theorem](../SquarePacking/Finite/EightDeletions.lean#L170) combines local checks at sides 17–21 with [cited results](finite-square-packing.md#eight-deletions-from-a-square-grid) at 16 and from 22 onward.

Check what each program contributes. For [narrow rectangles](#narrow-rectangles), the proof needs three inequalities checked over the reals. The 174 numerical examples illustrate the constructions. Removing those examples leaves the proof intact.

A successful CI run records which checks passed. To see what remains to be justified, read the hypotheses of the Lean theorem alongside its verification note. Independent review is a separate question.

## What the proofs use

The [finite cube results](finite-cube-packing.md) illustrate how the pieces fit together. The 16-cube argument combines a Lean deduction about real packings with a kernel check of 194 incidence patterns and external geometric searches. [Lean statement](../SquarePacking/CubePacking/Sixteen.lean) · [Input-by-input guide](../verification/external/sixteen/README.md#what-lean-proves)

| Example | What Lean proves | Other evidence or inputs |
|---|---|---|
| [Half-integer growth](wasted-space.md#the-cost-of-half-a-unit-in-square-packing) | [Matching lower and upper bounds](../SquarePacking/WastedSpace.lean#L81) with exponent $3/5$, also for any fixed nonzero fractional part | The [three-orientation construction](../SquarePacking/WastedSpace/Orientations.lean#L160) supplies the upper bound in Lean. |
| [Adding squares to a grid](adding-squares.md#the-first-extra-square) | Both bounds of order $k^{-2/5}+m/k$ for $1\le m\le k$ and the exact grid plateau | The [upper bound](../SquarePacking/WastedSpace/OrientationThreshold.lean#L179) uses at most three orientations. [Proof of the lower bound](../papers/one-more-square-above-a-grid.pdf#page=10) |
| [Uniform additive gap](adding-squares.md#the-uniform-additive-gap) and [one common tilt](adding-squares.md#one-tilt-for-all-large-grids) | Waste just above an integer, both additive gaps, explicit coordinates, common angle and cutoff orders | No external inputs. The [calculator](../verification/external/orientations/README.md#one-common-tilt) evaluates rational examples. |
| [Grid deficiency](grid-deficiency.md) | [Left limit and lower bound](../SquarePacking/Deficiency.lean), [sharp order of $c^\ast(k)$](../SquarePacking/Deficiency/Asymptotics.lean#L33), two-square join and [closed interval of limit points](../SquarePacking/Deficiency/Asymptotics.lean#L58) | The [four-orientation construction](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78) bounds the deletion cost and the normalized sequence in Lean. No external inputs. |
| [Deficiency coefficients](grid-deficiency.md#deficiency-coefficients) | Integer path argument, split contacts, four-wall optimization and signed-block identities | [Two recurrences and rational block tests](#deficiency-coefficients). The geometric arguments for the proposed coefficient estimates remain paper proofs. |
| [Effective deficiency](grid-deficiency.md#an-explicit-deletion-bound-for-every-grid) | Change of projection radius, summation over successive perimeter levels, extension from the initial scale and conversion to a floor | [Exact scalar checks](#effective-deficiency), the cited eight-deletion theorem and the paper’s geometric and analytic reductions. |
| [Twelve steps](grid-deficiency.md#twelve-steps-and-a-reusable-corner) | Removing one tile, restoring the notch, joining and overlapping boards, all starting indices, the sharp envelope gap and the 12, 17 and 20 step bounds | [Real arithmetic and three rational layouts](#twelve-steps) supply two local geometry tests and three lower bounds on strict packing counts. |
| [Tilted rows](adding-squares.md#tilted-rows-below-three-fifths) | Strip geometry, quarter turn, induction from one period, averaging, strict side and two-orientation waste from explicit inputs. | [Integer recipes, exact layouts and real arithmetic](#tilted-rows) supply the finite periods, the corner at 46, the small boards and the width estimates. |
| [Number of orientations](orientations.md#part-i-how-many-orientations-are-necessary) | Waste orders away from integers, two orientations on both sides of an integer, [exact optima and exceptions to two inclinations](orientations.md#noninteger-optima), [fixed angle lists](orientations.md#a-fixed-set-of-angles), [prescribed deletions](orientations.md#deleting-tiles-from-the-grid), [strict compression](orientations.md#strict-compression), [extra tiles](orientations.md#adding-tiles-to-a-grid) and the [explicit signed margin](adding-squares.md#the-explicit-tile-margin) | The [summed estimate](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L116) requires both slit width and maximum inclination at most $10^{-12}$. [Independent checks](#orientations-and-tilt) test block geometry, signed margins and compression constructions. |
| [Tilt counts and limiting profiles](orientations.md#part-ii-how-many-tiles-must-tilt-and-by-how-much) | Counts with [two or three orientations](orientations.md#counts-with-two-or-three-orientations), required scales [away from integers](orientations.md#how-many-tiles-must-turn), [above a grid](orientations.md#tilted-tiles-above-a-grid) and [under compression](orientations.md#four-simultaneous-tilt-counts), the [fourth inclination](orientations.md#when-a-fourth-inclination-is-necessary), [matching constructions](orientations.md#constructing-the-populations), [simultaneous sharp thresholds](orientations.md#sharp-counts-at-several-thresholds) and the [square-root criterion](orientations.md#prescribing-the-limiting-counts) | The [Lean proofs](orientations.md#verification) include both directions of the profile criterion. No external computation is required. |
| [Sharp $25/4$ minimum](wasted-space.md#how-little-can-half-a-unit-cost) | Patch masses, triangle interpolation, wall chords, rectangle bounds, sharpness and the signed shift estimate | Planar Brunn–Minkowski and [the finite and periodic checks](#finite-squares-and-half-integer-rectangles). |
| [43 and 58 squares](finite-square-packing.md#lower-bounds-for-43-and-58-squares) | Strict enlargement with a small rotation, line and selector counting, both budget contradictions | [Two geometric replays per board](#lower-bounds-for-43-and-58-squares) and a comparison with the Lean data |
| [Six deletions](finite-square-packing.md#six-deletions-from-a-square-grid) | Strict enlargement, local symmetries, signed trapezoids, finite selector directions, probe limits, the rectangle construction and the square and cube deductions | [Array checks, exact real inequalities and board replays](#six-deletions). The cube transfer adds the half-strip check. Sides 5–8 use [weighted planes](#weighted-planes). |
| [Seven deletions](finite-square-packing.md#seven-deletions-from-a-square-grid) | Tagged measures, boundary ownership, the strict projection endpoint, compensation and the eight deductions | [Eight finite calculations and real inequalities](#seven-deletions) for interval credits and the local alternatives |
| [Eight deletions](finite-square-packing.md#eight-deletions-from-a-square-grid) | Directional selectors, point credits, area and line charges, disjoint counting and the exact intervals at sides 17–21 | [Mass and single-tile checks](#eight-deletions). The combined range cites results at 16 and from 22 onward. |
| [Grid comparison](wasted-space.md#when-can-a-packing-beat-the-grid) | Strict waste above five and the exact threshold from the finite inequalities | Twelve local measures and [32 cited bounds](../verification/external/square-packing/data/survey.csv) |
| [Narrow rectangles](square-packing.md#narrow-rectangles) | Both constructions, the unique minimizing slope, the exact height test, the strict width test and the open capacity formula | [Three one-tile inequalities](#narrow-rectangles) for the lower bound. The paper treats uniqueness of the full packing. |
| [Göbel packings](square-packing.md#local-optimality-of-staircase-packings) | Local obstruction with layers, rigidity, counts and continuity | [Construction, incidence and motion checks](../verification/external/planar/goebel.py) |
| [Smaller Göbel packings](goebel-packings.md) | Assembly for 1,309, strict improvement from side 100, standard-strip extensions, the common cutoffs from the finite comparisons and the half-unit saving | [Rational packings and finite comparisons](#smaller-göbel-packings) below side 100 |
| [Changing the outer layer](goebel-packings.md#changing-the-outer-layer) | Construction, local inequalities, exceptional corners and the count from a mark cover and area estimates | [Exact coordinates and scope of the geometric inputs](#changing-the-outer-layer) |
| [One extra tile from grid size 42](adding-squares.md#one-extra-tile-below-the-half-unit-threshold) | [Upright borders](../SquarePacking/Finite/Goebel/Upper.lean#L176) preserve the two orientations and the side increment | [Exact packing of 1,765 squares](../verification/external/goebel/README.md#one-extra-square) |
| [Bounds for every tile count](goebel-packings.md#bounds-for-every-tile-count) | Two and three orientations, the strict half-unit bound, the grid corollary and sharpness of both powers | No external inputs |
| [Upright squares and diamonds](orientations.md#upright-squares-and-diamonds) | Waste and side comparisons given the geometric estimates | The [working manuscript](../papers/upright-squares-and-diamonds.pdf) derives the fractional-part, patch and transition bounds. |
| [Original corner score](square-packing.md#minimum-side-lengths-from-the-strip-measure) | Arbitrarily small parameters, the cap integral and the strict score comparison | [Support geometry and both shrinkings](../verification/external/planar/contact.py) |
| [Slicing appendix](../SquarePacking/WastedSpace/Slicing.lean) | Six-direction variation, angular energy, the periodic detector and the $25/4$ bound for $k\ge12750$ | [Pair estimates and third-body exclusion](#planar-geometry) |
| [Two-face transfer](../SquarePacking/CubePacking/Transfer.lean) | The orientation check implies the finite deletion bound and the real-side waste comparison. The cap estimate is analytic. | [Exact integer check](../verification/external/two-face/README.md) |
| [Six-face transfer](../SquarePacking/CubePacking/SixFace.lean) | Each accepted tree implies the corresponding wall estimate and deletion bound. | [Two rational checks](../verification/external/six-face/README.md) |
| [Nine cubic deletions](cubic-asymptotics.md#nine-ten-and-eleven-deletions-from-a-cubic-grid) | [Exact interval](../SquarePacking/CubePacking/NineDeletions.lean#L26) from $k^3-9$ through $k^3$ for $k\ge11$ | [Seven planar deletions](#seven-deletions), cited results from 15 and the [half-strip tree](#finite-transfers-from-the-plane) |
| [Ten cubic deletions](cubic-asymptotics.md#nine-ten-and-eleven-deletions-from-a-cubic-grid) | [Exact interval](../SquarePacking/CubePacking/TenDeletions.lean#L39) from $k^3-10$ through $k^3$ for $k\ge16$ | [Eight planar deletions](#eight-deletions), the cited cases and the [half-strip tree](#finite-transfers-from-the-plane) |
| [Eleven cubic deletions](cubic-asymptotics.md#nine-ten-and-eleven-deletions-from-a-cubic-grid) | [Exact interval](../SquarePacking/CubePacking/ElevenDeletions.lean#L23) from $k^3-11$ through $k^3$ for $k\ge32$ | [asa.jp’s nine-deletion theorem](#grid-deficiency-tables) and the [half-strip tree](#finite-transfers-from-the-plane) |
| [22 cubes](finite-cube-packing.md#why-22-cubes-need-side-three) | Exact minimum side three via the [21-point argument](../SquarePacking/Piercing/Finite.lean) | None |
| [19 cubes](finite-cube-packing.md#why-19-cubes-need-side-three) | The orientation cover implies the [42-mark budget](../SquarePacking/CubePacking/SideThree/Weight.lean) and the minimum side. | [Orientation subdivision](../verification/external/side-three-covers/README.md) |
| [Small cube counts](finite-cube-packing.md#small-counts-and-the-first-cube-beyond-a-grid) | Exact sides for 2–10 cubes and lower bounds for 12, 28 and 65 | Lean checks both the [two-layer packing and the lower bounds](../SquarePacking/CubePacking/SmallCounts.lean). |
| [Piercing and unavoidable sets](unavoidable-sets.md) | The jump from 8 to 11, larger grid bounds, packing transfers and the finite and periodic characterizations of density | The [side-two centre theorem through dimension seven](../SquarePacking/Piercing/Center.lean#L28) uses two external cover checks. |
| [Fractional piercing at side three](unavoidable-sets.md#fractional-piercing-at-side-three) | Both lower bounds, including the moving cubes and all boundary incidences, and left continuity for $L>\sqrt d$ | Only the upper bound of 18 uses the [42-mark orientation check](#fractional-piercing-at-side-three). |
| [Twenty ordinary marks](unavoidable-sets.md#twenty-marks-at-side-three) | Both minima equal 20. Lean handles the slab and layout reduction, escape, inscribed sets, chords and regional coverage from five checked inputs. | [Real inequalities, cell incidences, centre and orientation searches](../verification/external/twenty-marks/README.md#what-lean-proves) |
| [Planar piercing](piercing-density.md#piercing-unit-squares-in-the-plane) | $\rho_2=2/\sqrt3$, the integer-side interior limit, finite bounds, [periodic uniqueness](../SquarePacking/Piercing/Planar.lean#L59) and [optimal disk densities](../SquarePacking/Piercing/Planar/Disk/Annuli.lean) | Lean constructs the [periodic faces](../SquarePacking/Piercing/Planar.lean#L24), proves the induced Euler inequality and verifies the triangle estimates. No external calculations are needed. |
| [Twenty squares from 114 cubes](finite-cube-packing.md#twenty-squares-from-114-cubes) | Physical section areas, square directions, affine supports, the one-cube deduction and the common plane | [Real inequalities and two replays](#square-containing-sections). The external [20-square result](https://squaremath.org/cases/20.html) gives side five from 114 cubes. The [21-square result](https://squaremath.org/cases/21.html) suffices from 115. |
| [Weighted planes at sides 4–8](finite-cube-packing.md#weighted-parallel-planes) | A rational cover for a given side implies its entire interval of exact minimum sides | The [external C++ verifier](../verification/external/weighted-planes/README.md) checks the five finite covers. These results are computer-assisted. |
| [Two hypercubes through dimension seven](hypercube-packing.md#two-cubes-through-dimension-seven) | Two finite covers imply the centre theorem and $s_d(n)=2$ for $1\le d\le7$ and $2\le n\le 2^d$ | [Two C++ programs](../verification/external/dimension-seven/README.md) check the allocation and simplex covers. The [uniform bound in all dimensions](../SquarePacking/HypercubePacking/CommonBall.lean#L156) needs neither input. |
| [17 cubes](../verification/external/side-three/proof.md#scope-of-verification) | Motion and cross-edge deductions, vertex interpolation, counting, resolution and the interval $17\le n\le27$ under the local checks | [Subdivisions](../verification/external/side-three-covers/README.md), [oblique coefficients](../verification/external/oblique/README.md), [real inequalities, incidence and orientation tests](../verification/external/side-three/README.md#continuous-reductions) |
| [16 cubes](finite-cube-packing.md#sixteen-cubes-and-the-common-face) | Translation, mark budgets, owner maps, common face, 194 patterns, curve and rectangle contradictions, the interval through 27 and the eleven-deletion bound under the normalized checks | [Shared side-three checks](../verification/external/side-three/README.md#continuous-reductions), [ownership and assignment reductions](../verification/external/sixteen/README.md#from-a-separated-packing-to-the-owner-maps), [point comparisons and interval searches](../verification/external/sixteen/README.md#local-point-lists) |
| [Cubic waste](cubic-asymptotics.md#wasted-volume-at-real-side-lengths) | Upper bound with exponent $3/2$ at every real side $L\ge1$ | The matching lower estimate uses a boundary phase inequality still assumed in Lean. |
| [Cubic deficiency](cubic-asymptotics.md#the-shell-construction-and-strict-compression) | [Upper bound with exponent $11/8$](../SquarePacking/CubePacking/Asymptotics/DeletionUpper.lean#L20) from planar deficiency and shells, and the [earlier staircase bound](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L73) with exponent $7/5$ | Both upper bounds are unconditional. The [lower bound with exponent $13/12$](cubic-asymptotics.md#local-conservation-and-the-deletion-count) requires a counting estimate. |

## Lean proofs

Run the commands from the repository root with [Elan](https://lean-lang.org/install/). The [toolchain](../lean-toolchain) and [manifest](../lake-manifest.json) pin the dependencies.

```sh
lean --run verification/Imports.lean
lake exe cache get
lake build
lake env lean verification/Axioms.lean
lake env lean verification/Signatures.lean
lake env bash verification/replay.sh
```

- [Imports.lean](../verification/Imports.lean) reads the source headers. It checks that the root reaches every project module, that the [finite transfers and certificate checkers](lean.md#following-the-two-cube-transfers) build independently, and that the [two cubic upper bounds](cubic-asymptotics.md#the-shell-construction-and-strict-compression) can each use their own planar proof. It also checks which side-three subdivisions the 19- and 22-cube proofs can import.
- [Axioms.lean](../verification/Axioms.lean) checks the axiom dependencies of selected theorems against the expected lists.
- [Signatures.lean](../verification/Signatures.lean) uses representative public theorems with their advertised inputs. An added assumption would break the corresponding example.
- [replay.sh](../verification/replay.sh) replays the project modules and Daniel’s vendored staircase and above-integer proofs through Lean’s kernel in fresh processes.

For a smaller build, use `lake build SquarePacking.CubePacking.Finite` for the finite cube results or `lake build SquarePacking.CubePacking.GridCover` for the weighted-plane reduction alone. The [piercing library](../SquarePacking/Piercing.lean) builds with `lake build SquarePacking.Piercing`. The following targets check individual results.

```sh
lake build SquarePacking.Finite
lake build SquarePacking.Deficiency.Asymptotics
lake build SquarePacking.WastedSpace.GridThreshold
lake build SquarePacking.Piercing.Eleven
lake build SquarePacking.Piercing.Steps
lake build SquarePacking.Piercing.Planar
lake build SquarePacking.CubePacking.SmallCounts
lake build SquarePacking.CubePacking.Asymptotics.DeletionUpper
lake build SquarePacking.CubePacking.Asymptotics.Staircase
```

### Fractional piercing at side three

Build both lower bounds with `lake build SquarePacking.Piercing.SideThree.FractionalLower`. The theorems `SideThree.lower_one_prism` and `SideThree.lower_two_prisms` give $225/13$ and $52/3$ with no external inputs. [Averaging](../SquarePacking/Piercing/Fractional/Averaging.lean) · [Lower bounds](../SquarePacking/Piercing/SideThree/FractionalLower.lean)

The theorem [`SideThree.orbitGeometry`](../SquarePacking/Piercing/SideThree/Orbits.lean) constructs both families. All cubes fit from a common index onwards. For each fixed point the [eight cases](../SquarePacking/Piercing/SideThree/Orbits/Table.lean) bound the eventual hit counts, with the [eleven-hit estimate](../SquarePacking/Piercing/SideThree/Prisms.lean) on the exceptional boundary. The [centre construction](../SquarePacking/Piercing/SideThree/Orbits/Centre.lean) uses 32 copies of each of two opposite motions about one diagonal. This gives the same bounds as the [paper](../papers/fractional-piercing-at-side-three.pdf) and excludes all centre hits at each fixed vertex for sufficiently small tilts.

The [left-continuity theorem](../SquarePacking/Piercing/Fractional/Continuity.lean) applies in every dimension for $L>\sqrt d$. It translates wall-touching tiles into slightly smaller boxes and passes to a weak limit on their closed neighbourhoods. At side three, `SideThree.eventually_gt_seventeen` gives $\tau_3^\ast(L)>17$ for all $L$ sufficiently close to three from below.

For the interval with both endpoints, build `lake build SquarePacking.Piercing.SideThree`. The upper bound has its own geometric input, supplied by the 42-mark orientation subdivision. Replay it with `bash verification/external/side-three-covers/verify.sh orientation`. The expected count is 2,481 leaves. [Interval theorem](../SquarePacking/Piercing/SideThree.lean) · [Orientation witness](../verification/external/side-three-covers/README.md)

## External computation

The programs below run separately from the kernel. For each mixed proof, check both the Lean deduction and the external inputs it names. The compiled Lean programs use the same arithmetic definitions as the proofs. Their exit status records the result of an execution. It adds no theorem, axiom or global instance to the library.

### Orientations and tilt

Run the Lean proofs and the [finite examples](../verification/external/orientations/README.md) separately. The Python scripts require Python 3.10 or later and use only the standard library.

```sh
lake build SquarePacking.Finite.GridCutoffs
lake build SquarePacking.WastedSpace.OrientationThreshold SquarePacking.WastedSpace.TwoOrientations
lake build SquarePacking.WastedSpace.FixedOrientations.Improvement SquarePacking.WastedSpace.TiltCounts
lake build SquarePacking.WastedSpace.Chords SquarePacking.WastedSpace.TwoOrientationLower
lake build SquarePacking.WastedSpace.TwoOrientationAbove SquarePacking.WastedSpace.TwoOrientationBelow
lake build SquarePacking.WastedSpace.TiltScales SquarePacking.WastedSpace.GridThreshold.StrictSign
lake build SquarePacking.WastedSpace.CompressionAngles
lake build SquarePacking.WastedSpace.NonintegerOptima
lake build SquarePacking.WastedSpace.TailProfiles
python3 -IBu verification/external/orientations/block.py
python3 -IBu verification/external/orientations/signed_margin.py
python3 -IBu verification/external/orientations/compression_angles.py
python3 -IBu verification/external/orientations/fixed_tilt.py --test
```

Run `lake build SquarePacking.WastedSpace.TiltScales.SimultaneousTails` to build the simultaneous counts on their own. The [simultaneous tail theorems](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean) are entirely in Lean. The kernel checks the construction and necessity for any fixed finite target set, the choice $D\ge2000$ for exactly one extra tile and the unique set of $m-2$ targets for $m\ge3$ orientations.

[TailProfiles](../SquarePacking/WastedSpace/TailProfiles.lean) proves both directions of the [square-root summability criterion](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L56) in Lean. The [localized diagonal estimate](../SquarePacking/WastedSpace/TailProfiles/Diagonal.lean#L28) gives [separated tails and the bound on lower limits](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L37), including along sequences of sides. The [construction](../SquarePacking/WastedSpace/TailProfiles/Realize.lean) gives ordinary limits and, for $K\le1/100$ and $D\ge2000$, exactly $k^2+1$ tiles at $L=k+Dk^{-2/5}$ for all sufficiently large $k$. No external computation is needed. See the [criterion and examples](orientations.md#prescribing-the-limiting-counts).

[FixedOrientations.Improvement](../SquarePacking/WastedSpace/FixedOrientations/Improvement.lean) combines the [signed grid test](../SquarePacking/WastedSpace/OrientationThreshold/Test.lean#L208) and the [inclination gap estimate](../SquarePacking/WastedSpace/FixedOrientations.lean#L74). Lean constructs a smaller packing with at most one tilt in addition to upright for every sufficiently large noninteger side. This proof works for every fixed finite list and is independent of the numerical diamond cutoff.

[NonintegerOptima](../SquarePacking/WastedSpace/NonintegerOptima.lean) is entirely in Lean. The [uniform three-orientation construction](../SquarePacking/WastedSpace/NonintegerOptima/Upper.lean#L106) and the two-orientation waste laws imply the [optimality criterion](../SquarePacking/WastedSpace/NonintegerOptima/Optimal.lean#L49) and [side savings](../SquarePacking/WastedSpace/NonintegerOptima/Savings.lean#L63). For the [count outside two inclinations](../SquarePacking/WastedSpace/NonintegerOptima/Exceptions.lean#L70), Lean proves the [two-inclination obstruction](../SquarePacking/WastedSpace/NonintegerOptima/Height.lean#L182) below the upper integer and uses [three disjoint populations](../SquarePacking/WastedSpace/NonintegerOptima/Above.lean#L65) above the lower integer.

[CompressionAngles](../SquarePacking/WastedSpace/CompressionAngles.lean) proves both deletion bounds for [three](../SquarePacking/WastedSpace/CompressionAngles/Three.lean#L56) and [four](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78) orientations. Lean checks the two wall slopes, placement and tile counts through the [assembled square](../SquarePacking/WastedSpace/CompressionAngles/Square.lean#L23). The [same packing](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33) attains all three bounds for tiles outside short lists of inclinations. The [interval proof](../SquarePacking/WastedSpace/CompressionAngles/Interval.lean#L53) compares the optimal side lengths and bounds the exceptions throughout the interval.

The default runs test 33 whole staircase blocks, 960 signed margins, three normalization identities and [60 compression instances](../verification/external/orientations/README.md#strict-compression). The examples are independent of the Lean proofs.

### Grid deficiency tables

Run these commands from the repository root with Python 3.

```sh
python3 -IB verification/external/grid-deficiency/figure.py --check
python3 -IB verification/external/steps/verify.py
```

The [table check](../verification/external/grid-deficiency/figure.py) reads the two tile counts for each [grid size](grid-deficiency.md#values-and-bounds-by-grid-size), recomputes the interval for $c^\ast(k)$ and compares the saved plot. It also checks the [thresholds](grid-deficiency.md#fixed-deletion-thresholds) against the finite rows, uniform ranges and two-angle cutoffs. Omit `--check` to redraw the figure. For sides 19–25 it verifies the [seven rational packings](../verification/external/grid-deficiency/README.md) against the counts in the table. The [second command](../verification/external/steps/README.md#finite-inputs) checks the three packings for the increment bounds at 13, 18 and 21. Both checks use the same 423-tile certificate and run offline in CI.

These checks use the cited results as inputs. In particular, the [four marked rows](grid-deficiency.md#reported-equalities) rely on separate submissions. The [nine-deletion argument](https://github.com/asa20261224/squares-k2-minus-9/tree/fe374ed5898eb224bfd5237345328c46210ced64) uses Lean's `native_decide` for finite calculations. Its 26 December 2026 revision starts at 32, improving on 34 in the [original announcement](https://github.com/jlevy/squares/issues/1450). The local workflow does not replay that project.

#### Reconstructing the larger packings

The [optional reconstruction](../verification/external/grid-deficiency/README.md#sources-and-reconstruction) uses SciPy and the Squares Project atlas to find rational coordinates. The [integer checker](../verification/external/steps/verify.py) verifies strict wall clearance and every pair of tiles using the saved coordinates alone. The atlas and solver are needed only to repeat the search.

### Deficiency coefficients

```sh
lake build SquarePacking.Deficiency.Coefficients SquarePacking.Deficiency.Asymptotics
python3 -IBu verification/external/coefficients/separated.py
python3 -IBu verification/external/coefficients/blocks.py
```

The [verification notes](../verification/external/coefficients/README.md) distinguish the two uses of computation. The lower-bound checker exhausts the steps of a finite recurrence. The upper-bound checker samples individual signed blocks. Neither verifies the asymptotic geometry. Both main lower coefficients above eight require Appendix P, including the elementary argument that avoids the recurrence.

For the [middle-angle addendum](../verification/external/coefficients/README.md#middle-angles), Lean verifies the estimate for a split, the summation over distinct endpoints, the two-strip weights and the bound from `JointWalls`. The paper supplies the geometric incidence map, phase estimates and passage to this wall inequality. The improved coefficient is conditional on that argument.

The [interval of limit points](../SquarePacking/Deficiency/Asymptotics.lean#L58) is independent of both coefficient estimates and both Python checks. The [join](../SquarePacking/Deficiency/Coefficients/Join.lean#L52) gives $D(m+n)\le D(m)+D(n)+1$. The [four-orientation bound](../SquarePacking/Deficiency/Asymptotics.lean#L51) supplies the eventual boundedness needed by the [crossing argument](../SquarePacking/Deficiency/Coefficients/Limits.lean#L45).

### Effective deficiency

```sh
lake build SquarePacking.Deficiency.Effective.Bound
python3 -IBu verification/external/effective/verify.py
```

The [all-grid bound](../SquarePacking/Deficiency/Effective/Bound.lean#L104) has three explicit inputs. The earlier [asymptotic lower bound](../SquarePacking/Deficiency.lean#L23) is independent of them.

| Input | Status |
| --- | --- |
| `Eight` | [asa.jp after Poojan Vachharajani](https://github.com/jlevy/squares/issues/1399), [pinned proof](https://github.com/asa20261224/squares-k2-minus-8/tree/c393827610a703c1f017c534c4a9905e49971070). Used as a cited theorem. The external Lean computations are outside this workflow. |
| `Checks` | The [checker](../verification/external/effective/README.md) verifies the rate bounds for $9\le d\le100$ and the triangle bound at $N=4.65$. It uses integers and rational arithmetic. |
| `Reduction` | The [paper](../papers/two-angle-thresholds-for-square-deficiency.pdf) derives the [path inequalities](../SquarePacking/Deficiency/Effective/Levels.lean) and [normalized Fourier estimates](../SquarePacking/Deficiency/Effective/Tail.lean) for a hypothetical compression. These geometric and analytic steps remain unformalized. |

The [nine-deletion theorem](../SquarePacking/Deficiency/Effective/Bound.lean#L45) uses the geometric reduction and one scalar calculation at $4030$. It is independent of `Eight`. The [one-deletion theorem](../SquarePacking/StripMeasure.lean#L71) is already in Lean.

### Twelve steps

```sh
lake build SquarePacking.Deficiency.Steps.Envelope
python3 -IBu verification/external/steps/geometry.py
python3 -IBu verification/external/steps/verify.py
```

The [Lean theorems](../SquarePacking/Deficiency/Steps/Envelope.lean) take the corner projections and the column clearance inequalities as explicit hypotheses. [Z3 checks the inequalities](../verification/external/steps/README.md#geometric-inputs) over the reals. The bound $0\le D(k)-F(k)\le1$ uses no finite packing files. Each numerical interval bound uses just one of the [three rational packings](../verification/external/steps/README.md#finite-inputs), checked with integers in Python.

### Tilted rows

Run from the repository root with Python 3.10 or later and `z3-solver==4.15.4.0` for the second command.

```sh
python3 -IBu verification/external/tilted-rows/certificates.py
python3 -IBu verification/external/tilted-rows/arithmetic.py
python3 -IBu verification/external/tilted-rows/layouts.py --test
python3 -IBu verification/external/tilted-rows/figures.py --check
```

The [integer checker](../verification/external/tilted-rows/certificates.py) supplies the initial strips for [induction](../SquarePacking/Finite/TiltedRows/Repeat.lean#L70), including the common slope $1/5$ from $165$. It also checks every board below $512$ for the waste bound. The [real arithmetic checker](../verification/external/tilted-rows/arithmetic.py) proves the inequalities in [WidthCheck](../SquarePacking/Finite/TiltedRows/Envelope.lean#L120). Lean proves the geometric and averaging arguments and the [final estimate](../SquarePacking/Finite/TiltedRows/Envelope.lean#L146) given these inputs.

The [coordinate checker](../verification/external/tilted-rows/layouts.py) verifies the exceptional overlap at $46$ and tests representative ordinary joins. The figures are regenerated from the same coordinates and compared with the published SVGs. [Proof inputs and CSV export](../verification/external/tilted-rows/)

### Narrow rectangles

```sh
lake build SquarePacking.Finite.Narrow
python3 -m pip install z3-solver==4.15.4.0
python3 -IBu verification/external/narrow/verify.py
python3 -IBu verification/external/narrow/examples.py --check
```

[Lean](../SquarePacking/Finite/Narrow.lean) constructs both packings and proves strict convexity and uniqueness of the minimizing slope directly. The lower bound uses [three local inequalities](../SquarePacking/Finite/Narrow/Variation.lean#L20). The [external check](../verification/external/narrow/README.md) uses exact real arithmetic for these inequalities. The correspondence between the solver formulas and Lean is checked by inspection.

The example script tests 174 layouts numerically and checks the two illustrations. The proof is independent of these examples. Section 7 of the [paper](../papers/unit-squares-in-strips-of-width-below-two.pdf) gives a separate analytic proof of geometric uniqueness when the optimum beats the upright stack.

### Smaller Göbel packings

The [rational certificates](../verification/external/goebel/README.md) specify 179 layouts. Check all 546,441 unit squares, the [23 comparisons](goebel-packings.md#individual-upper-bounds) and the finite family reductions with Python 3.10 or later. The last command checks the introductory diagram, the three comparison figures, the outer-layer diagram and the results table against the formulas and data.

```sh
lake build SquarePacking.Finite.Goebel.Composition SquarePacking.Finite.Goebel.Sharp
lake build SquarePacking.Finite.Goebel.Cutoffs
lake build SquarePacking.Finite.Goebel.Savings SquarePacking.Finite.Diamonds
python3 -IB verification/external/goebel/verify.py --tiles
python3 -B verification/external/goebel/figures.py --check
```

[Goebel.Composition](../SquarePacking/Finite/Goebel/Composition.lean) proves the bound for $m^2+13$ tiles from $m=36$ and the strict comparison for 1,309. Its two inputs are checked by the [unit-square verifier](../verification/external/goebel/unit_squares.py). The unrestricted cutoff uses 38 more layouts alongside the 140 rectangle certificates. The original restricted-angle comparisons are checked separately. [Source credits](../verification/external/goebel/README.md#sources-and-licenses)

[Goebel.Bands](../SquarePacking/Finite/Goebel/Bands.lean) checks the interval for a stack, solves the height equation and proves both comparisons of the mean. [Goebel.Average](../SquarePacking/Finite/Goebel/Average.lean) proves the counting bound for one shift shared by every stack height in a band. [Goebel.Assembly](../SquarePacking/Finite/Goebel/Assembly.lean) places those tiles, proves disjointness and joins both bands to a grid.

* **From side 100 onward**, [Goebel.Comparison](../SquarePacking/Finite/Goebel/Comparison.lean) proves strict improvement for every family and its extensions, including the grid case. For standard strips it also turns a mean above $N_m-1$ into a packing of $N_m$ tiles at side $m+13/20$. Both proofs are entirely in Lean.
* **Below side 100**, the checker supplies the packing inputs to [StripChecks](../SquarePacking/Finite/Goebel/Strips.lean#L26) and [CutoffChecks](../SquarePacking/Finite/Goebel/Cutoffs.lean#L34). Lean derives the [standard-strip bounds](../SquarePacking/Finite/Goebel/Strips.lean#L41), their [extension to all earlier strips](../SquarePacking/Finite/Goebel/Strips.lean#L92) and the [common cutoffs](../SquarePacking/Finite/Goebel/Cutoffs.lean#L116) of 688, 1,309 and 1,311. The [checker documentation](../verification/external/goebel/README.md#coverage) maps the inputs to the finite ranges.

For the [general bounds](goebel-packings.md#bounds-for-every-tile-count), building `SquarePacking.Finite.Goebel.Sharp` also builds [Goebel.Variable](../SquarePacking/Finite/Goebel/Variable.lean) and [Goebel.Upper](../SquarePacking/Finite/Goebel/Upper.lean). The former chooses the stack height and tilt. The latter proves `side_two`, `side_half`, `above_grid` and `side_three` for the actual minimum sides. [Goebel.Sharp](../SquarePacking/Finite/Goebel/Sharp.lean) deduces matching lower bounds at $k^2+1$ from the first extra tile. These results require no certificate checks.

[Goebel.Families](../SquarePacking/Finite/Goebel/Families.lean) checks the excess bound for all three count formulas and any number of upright extensions. [Goebel.Savings](../SquarePacking/Finite/Goebel/Savings.lean) proves the [half-unit saving and staircase limit](goebel-packings.md#the-half-unit-saving) with the uniform three-orientation construction. Both results are entirely in Lean.

[Diamonds](../SquarePacking/Finite/Diamonds.lean) constructs the smaller packing from the waste and fractional-part bounds for arbitrary upright–diamond packings. The geometric inputs to those bounds are under review. Its [near-grid result](../SquarePacking/Finite/Diamonds.lean#L106) uses only the general upper bound and area.

### Changing the outer layer

The [ring result](goebel-packings.md#changing-the-outer-layer) has two distinct verification paths.

```sh
lake build SquarePacking.Finite.Goebel.Ring
python3 -IB verification/external/goebel/ring.py
```

* **Construction.** [Construction](../SquarePacking/Finite/Goebel/Ring/Construction.lean) proves containment, pairwise disjoint interiors, the front indices, the total count and the strict side comparison for the whole family. At $(13,18)$, [packing668](../SquarePacking/Finite/Goebel/Ring.lean) gives a packing indexed by 668 tiles at the exact side. The independent [coordinate check](../verification/external/goebel/README.md#the-outer-layer-at-688) verifies both layouts in the figure, including the 108 prescribed positions.
* **Upper bound.** [Local](../SquarePacking/Finite/Goebel/Ring/Local.lean) checks the projection inequalities and the endpoint cases. [Slice](../SquarePacking/Finite/Goebel/Ring/Slice.lean) derives the bound on a tilted square missing a finite row of equally spaced marks, including the case with deleted endpoints. [Marks](../SquarePacking/Finite/Goebel/Ring/Marks.lean) proves that the stated corner conditions allow at most one exceptional square at each corner and counts the tiles from a cover. [Ring](../SquarePacking/Finite/Goebel/Ring.lean) deduces the loss, the cutoff $b\ge9$ and the 672 bound from the cover and the enclosed-area inequality. It derives the vacancy bounds given the exterior-area estimate.

The upper bound is **partially formalized**. The [manuscript](../papers/changing-the-outer-layer-of-a-goebel-square.pdf) supplies the reduction from an arbitrary packing to strict separation, coverage by the indicated marks or corner conditions, and the area arguments for enclosed and crossing tiles. The CSV check establishes only the concrete packings.

### Planar geometry

The [coordinate guide](../verification/external/planar/README.md) gives the witnesses and the correspondence between the real inequalities and the Lean statements. Run these commands with the same Z3 version as CI.

```sh
python3 -m pip install z3-solver==4.15.4.0
python3 -IBu verification/external/planar/goebel.py
python3 -IBu verification/external/planar/contact.py
python3 -IBu verification/external/planar/slicing.py
```

* The [Göbel bound](../SquarePacking/Finite/Goebel.lean) holds for any selection satisfying the local hypotheses. The script identifies the tiles in the full arrangement and checks both motions. Lean proves the [equality constraints](../SquarePacking/Finite/Goebel/Rigidity.lean) and [continuity](../SquarePacking/Finite/Goebel/Motion.lean).
* The [contact-square proof](../SquarePacking/StripMeasure/Contact.lean) integrates the checked profile and bounds the residual score. The concentric shrink loses the boundary atom. The shrink about a vertex retains it and shows the missing edge incidence.
* The [slicing inputs](../SquarePacking/WastedSpace/Slicing/Sites.lean) are `Checks.pair` and `Checks.third`. The script checks the real inequalities for the separators, widths, probes and exclusion of a third body. Lean [assembles arbitrary finite packings](../SquarePacking/WastedSpace/Slicing/Pairs.lean) and derives [both inequalities](../SquarePacking/WastedSpace/Slicing.lean). This argument is independent of the periodic fields below.

### Finite squares and half-integer rectangles

Use Bash, Python 3.10+ and a C++17 compiler with signed `__int128` and the undefined-behavior sanitizer. The [checker](../verification/external/square-packing/README.md) reads local rational witnesses. The separate real-arithmetic checks use Z3. Install the pinned package once in the Python environment used for the checks.

```sh
python3 -m pip install z3-solver==4.15.4.0
python3 -IBu verification/external/square-packing/reduction.py
bash verification/external/square-packing/verify.sh all
```

| To check | Run after `dir=verification/external/square-packing` |
| --- | --- |
| $P(6.5)=36$ | `bash "$dir/verify.sh" finite --n 37` |
| $W(k+1/2)\ge25/4$ for all $k\ge6$ | `bash "$dir/verify.sh" finite --n 37 51 67 85 105 127` and `bash "$dir/verify.sh" half` |
| The finer rectangle bound and $1/(84L)$ gain | `bash "$dir/verify.sh" rectangles` |
| The twelve local boards used for the grid comparison | `bash "$dir/verify.sh" finite --n 37 42 50 51 65 66 67 74 83 84 85 93` |
| All fifteen endpoints in the original table | `bash "$dir/verify.sh" finite` |

A covering measure with mass below $n$ gives $s(n)>L$. The [triangle estimate](../SquarePacking/Finite/Patches/Triangle.lean) uses planar Brunn–Minkowski for each retained rectangle. It combines the three vertex bounds at a common center. The same proof applies to all 15 finite measures and both periodic arrays. For small wall tilts the [strip estimate](../SquarePacking/Finite/Strips.lean) integrates affine chords. The [external reduction](../verification/external/square-packing/reduction.py) checks the angular bins, clipping, signed cap errors, period indices and supplement multiplicities. The C++ replays traverse the boxes.

Lean reads the same `field16.txt` as the external verifier. It proves the weight on each open mesh cell, the unit lower bound in the central rectangle and the cell bounds for the two wall envelopes. The replay below checks the integer mass sums on sides $16.5$ and $17.5$, the four-supplement overlap, and the exact maximum of the aligned 23-cell sums. [Fine density](../SquarePacking/Finite/FineGrid.lean) · [Cell bounds](../SquarePacking/Finite/FineGrid/Cells.lean) · [Numerical replay](../verification/external/square-packing/CheckFineGrid.lean)

```sh
lake build SquarePacking.Finite.Envelope
lake env lean --run verification/external/square-packing/CheckFineGrid.lean
```

For $L=k+1/2$, `FineGrid.wallGains` takes only $k\ge16$. It bounds the fine mass gained by either signed coordinate clamp by $B|t|$, where $B=649050539567/32000000000$. Each new chord has length at most $|t|$. Wall contact puts the translated square within depth $\sqrt2$, and its tangential projection fits inside a $23/16$ window. Lean integrates the chord bound against the wall profile on that window. [Chord geometry](../SquarePacking/Finite/Clamping/Chords.lean) · [Mass estimate](../SquarePacking/Finite/FineGrid/Shift.lean) · [Wall-gain theorem](../SquarePacking/Finite/FineGrid/Windows.lean)

Between neighboring mesh positions the window integral is a linear interpolation of their aligned sums. Every aligned run on a half-integer board occurs on the 280-cell strip with three interior periods, including runs from the 264-cell board. The kernel checks all 258 aligned sums and checks the 280 cell weights against both coordinate profiles. The separate replay above also finds the exact maximum on each strip. [Period reduction](../SquarePacking/Finite/FineGrid/Periods.lean) · [Kernel certificate](../SquarePacking/Finite/FineGrid/Certificate.lean) · [Interpolation](../SquarePacking/Finite/FineGrid/Windows.lean)

[Patches.gain](../SquarePacking/Finite/Patches.lean) uses the same fine density for coverage and the wall estimate. Lean sums the block masses, counts overlapping supplements, transfers local patch bounds and identifies the fine measure off the mesh lines. The external inputs are `FiniteChecks`, `CoarseChecks` and `FineChecks`. They specify the local triangle or chord witnesses and the correspondence between patches and array cells. The index checks allow arbitrary numbers of complete periods. [Local regions](../SquarePacking/Finite/Periodic.lean) · [Enlargement](../SquarePacking/Finite/Envelope.lean) · [Basic half-integer results](../SquarePacking/Finite/HalfIntegers.lean)

Both implementations export the finite counts, scaled sides and input flags. Compare them from the repository root in Bash.

```sh
set -o pipefail
dir=verification/external/square-packing
python3 "$dir/verify.py" inputs | diff -u "$dir/inputs.txt" -
lake build SquarePacking.Finite.Endpoints
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
```

CI runs the geometric replays with local witness data and compares all 47 rows in a separate job. The grid deduction uses 12 local measures and 32 lower bounds from the survey. The other three boards supply the $k+7/16$ bound at $n=104$ and half-integer exclusions at $n=105,127$. The `inputs` and `all` commands read the survey. [Grid deduction](../SquarePacking/Finite/Grid.lean) · [Survey bounds and their sources](../verification/external/square-packing/data/survey.csv)

### Six deletions

Use Python 3.10+, the Python bindings for Z3 and a C++17 compiler supporting signed `__int128` and the undefined-behavior sanitizer. CI installs `z3-solver==4.15.4.0` in Python 3.12. Run these commands from the repository root.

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

The [full replay](../verification/external/six-deletions/README.md) combines [universal real inequalities](../verification/external/six-deletions/rules.py) with integer subdivisions for the corner, wall and side-nine board. It also runs de Winter’s earlier certificates for sides 10–13. The [Lean export](../verification/external/six-deletions/Export.lean) checks the budgets and [array conditions](../SquarePacking/Finite/SixDeletions/LayoutCheck.lean). The layout comparison covers the 36,104 board and local entries, the four frozen grids, all 32,580 side-nine line entries and all 52,104 selector images.

The last command supplies the half-strip input for the cube corollary at $k\ge9$. To extend the cubic interval to $k\ge5$, also run the [weighted-plane checks](#weighted-planes).

Lean [reduces the local poses](../SquarePacking/Finite/SixDeletions/Reduction.lean), [integrates signed trapezoids](../SquarePacking/Finite/SixDeletions/Trapezoids.lean) and derives `PoseChecks` and `Uniform` from [the replay inputs](../SquarePacking/Finite/SixDeletions/Interpolation.lean). The [external checks](../verification/external/six-deletions/README.md#continuous-placements) supply the interval and trapezoid bounds for each placement region, including triangles and the joint vertical estimate. The [extension theorem](../SquarePacking/Finite/SixDeletions/Extension.lean) applies to every $a,b\ge14$.

For the separate obstruction at sides 6–9, [finite comparisons](../verification/external/six-deletions/obstruction.py) on every rotated probe give the [one-sided limits](../SquarePacking/Finite/SixDeletions/ProbeLimits.lean). The [extension bound](../SquarePacking/Finite/SixDeletions/Obstruction.lean) rules out keeping the prescribed corner weights.

At side nine Lean [proves the finite direction reduction](../SquarePacking/Finite/SixDeletions/Directions.lean) and [constructs a strict cover](../SquarePacking/Finite/SixDeletions/Nine.lean) from the line bounds and paid selector tests. The proof uses the second replay’s threshold of 997,500,000. The stronger replay is an independent check on the same data. Neither the solver nor the C++ executions are replayed by the Lean kernel.

### Lower bounds for 43 and 58 squares

Run from the root with Python 3.10 or later and a C++17 compiler supporting signed 128-bit integers and the undefined-behavior sanitizer. Set `CXX=clang++` if needed.

```sh
set -o pipefail
dir=verification/external/six-deletions/shortened
python3 -IBu "$dir/verify.py" --sanitize
lake build SquarePacking.Finite.SixDeletions.Shortened
lake env lean --run "$dir/Export.lean" | python3 -IBu "$dir/verify.py" --check-layout
```

The [driver](../verification/external/six-deletions/shortened/verify.py) reverses all 57 edits, checks the original digests and computes the new costs. Both C++ implementations then cover the full placement domain. The budget margins are 37 for 43 squares and 48 for 58. The last command compares both meshes, 16,182 horizontal line entries and 38,384 selector images with the Lean decoder. The geometric replays are separate from the side-nine and uniform checks.

[Board.Checked](../SquarePacking/Finite/SixDeletions/Shortened.lean#L42) states the required per-tile estimates. Lean [perturbs a hypothetical smaller packing](../SquarePacking/Finite/SevenDeletions/Tilt.lean#L79) so all closed tiles are disjoint and have positive reduced tilt. It [sums the charges](../SquarePacking/Finite/SixDeletions/Shortened.lean#L54) to deduce the two weak lower bounds. [Weight derivation and source credits](../verification/external/six-deletions/shortened/)

### Seven deletions

The [finite results](finite-square-packing.md#seven-deletions-from-a-square-grid) cover $k^2-7$ tiles for $7\le k\le14$. Each count has its own field. Run the checks from the repository root with GCC, OpenMP and Python 3.

```sh
dir=verification/external/seven-deletions
python3 -m pip install z3-solver==4.15.4.0
python3 -IBu "$dir/geometry.py"
lake build SquarePacking.Finite.SevenDeletions
python3 -IBu "$dir/check.py" --inputs | diff -u "$dir/inputs.txt" -
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
bash "$dir/verify.sh"
```

The comparisons check all eight sizes, thresholds, rounded costs and residual allowances. The last command recomputes the geometric bounds for every board. Append a tile count such as `114` for a single result or `small` for the four strict bounds. [Instructions and source notices](../verification/external/seven-deletions/README.md)

The [Lean proofs](../SquarePacking/Finite/SevenDeletions.lean) handle contact by [one-sided ownership](../SquarePacking/Finite/SevenDeletions/Boundary.lean) for $42$, $57$ and $74$ squares. For $93$ squares, the [endpoint lemma](../SquarePacking/Finite/SevenDeletions/Contact.lean) proves that the mass claimed by several perturbed tiles tends to zero. The field must charge each tilted tile at least $`997\,866\,000`$ ticks, cost at most $`92\,801\,065\,491`$ ticks and give zero mass to each level of an oblique projection. The last property follows because the projection varies with nonzero slope along each parameter line.

[Lines.lean](../SquarePacking/Finite/SevenDeletions/Lines.lean) integrates tagged segments, proves tilted boundary nullity and identifies the claims on ordinary tags. Each correction can use a diameter of the disk with the same mass. The test pays only for whole disks. [Requests.lean](../SquarePacking/Finite/SevenDeletions/Requests.lean) constructs the compensation data at side eleven. The external [geometry checks](../verification/external/seven-deletions/geometry.py) and the subdivision supply the interval bounds and local tests. [check.py](../verification/external/seven-deletions/check.py) checks the graph on 96 marks and all 36 residual group caps, totaling 2,607,456 ticks.

### Eight deletions

The [five local results](finite-square-packing.md#eight-deletions-from-a-square-grid) use two kinds of certificate. Each Lean theorem assumes an exact mass and a lower bound on the charge of a single tilted tile. [Check.lean](../verification/external/eight-deletions/Check.lean) reads the same files as the external verifiers and evaluates the five mass functions.

- **Sides 17 and 18.** Lean proves [the point test](../SquarePacking/Finite/EightDeletions/Selectors.lean#L107), [disjoint selector counting](../SquarePacking/Finite/EightDeletions/Selectors.lean#L161) and the [deductions for 281 and 316 tiles](../SquarePacking/Finite/EightDeletions/Selectors.lean#L200). The [C++ checker](../verification/external/eight-deletions/selectors/README.md) subdivides the center and slope domain into five slope bands, starting with 128,000 and 144,500 boxes respectively. The [interval estimates and rounding analysis](../verification/external/eight-deletions/selectors/PROOF.md) remain outside Lean.
- **Sides 19 through 21.** [Lean](../SquarePacking/Finite/EightDeletions.lean#L125) counts the reflected cell and line charges and gives the deductions for 353, 392 and 433 tiles. The tables use 212,040 weights on a $1/48$ mesh at side 19 and 60,000 and 66,024 on a $1/24$ mesh at sides 20 and 21. The [C checker](../verification/external/eight-deletions/README.md) uses two subdivisions of each board. Both rely on the same [geometric and rounding estimates](../verification/external/eight-deletions/PROOF.md) outside Lean.

Run from the repository root with Python 3.10 or later and C and C++17 compilers supporting signed 128-bit integers. The selector checker also needs POSIX threads.

```sh
dir=verification/external/eight-deletions
bash "$dir/selectors/verify.sh"
python3 -IBu "$dir/verify.py" --all
lake build SquarePacking.Finite.EightDeletions
lake env lean --run "$dir/Check.lean"
```

To check one board, append `17` or `18` to the shell command, or `--side 19`, `--side 20` or `--side 21` to the Python command. The [joint statement for $k\ge16$](../SquarePacking/Finite/EightDeletions.lean#L170) takes the cited cases at 16, 22, 23 and from 24 onward as separate hypotheses.

### Finite transfers from the plane

```sh
lake build SquarePacking.CubePacking.Transfer SquarePacking.CubePacking.WastedVolume
lake exe checkTwoFace

lake build SquarePacking.CubePacking.SixFace
lake exe checkSixFace

lake build SquarePacking.CubePacking.NineDeletions
lake build SquarePacking.CubePacking.TenDeletions
lake build SquarePacking.CubePacking.ElevenDeletions
```

The [two-face checker](../verification/external/two-face/README.md) tests `Dichotomy.Covered` by recursive subdivision. The [six-face checker](../verification/external/six-face/README.md) validates one tree for each `SixFace.Replay` hypothesis. Lean proves the implications for all real orientations. The general hypercube comparison with an unspecified positive constant is independent of these computations.

**Nine, ten and eleven cubic deletions.** For a single side, [the transfer](../SquarePacking/CubePacking/SixFace.lean#L98) uses `SixFace.Replay .halfStrip` and $s(k^2-j)=k$. Lean checks the integer inequality $62d\le75j+44$ and proves the [full interval](../SquarePacking/CubePacking/SixFace.lean#L106) from $k^3-d$ through $k^3$. The same half-strip replay serves all three ranges.

- For $j=7$, [Lean combines](../SquarePacking/Finite/SevenDeletions.lean#L77) the [local checks](#seven-deletions) at 11–14 with [de Winter at 15–18 and Vachharajani from 19](grid-deficiency.md#guarantees-for-larger-grids).
- For $j=8$, the [combined result](../SquarePacking/Finite/EightDeletions.lean#L170) uses the [local checks](#eight-deletions) at 17–21 and the [cited equalities](finite-square-packing.md#combined-range) at 16 and from 22.
- For $j=9$, [the theorem](../SquarePacking/CubePacking/ElevenDeletions.lean#L23) assumes the [external planar result](#grid-deficiency-tables) for all $k\ge32$.

### Side three

For **16 cubes** run the full replay and the continuous reductions. The full replay includes the inherited searches and compares all geometric groups with their recorded outputs. The separate Python checks use `z3-solver==4.15.4.0`, compare point arrays with the actual assignments and check the inequalities used in the reductions. The shorter `new` replay covers the final enumeration and four common-face search groups. [16-cube verification guide](../verification/external/sixteen/README.md)

```sh
lake build SquarePacking.CubePacking.Sixteen
bash verification/external/sixteen/verify.sh all
for test in near tilted centres corners incidence; do
  python3 -IBu "verification/external/side-three/$test.py" || exit 1
done
python3 -IBu verification/external/sixteen/local/run.py

# Just the new enumeration and geometric checks
bash verification/external/sixteen/verify.sh new
```

For **19 cubes** only the orientation subdivision is needed. For **17 cubes** use all five subdivisions, the oblique coefficients and the four groups of geometric searches. Its Lean theorem takes four geometric inputs in addition to six certificate hypotheses. For **22 cubes** the Lean proof suffices. [17-cube theorem](../SquarePacking/CubePacking/Seventeen.lean#L52) · [Certificate hypotheses](../SquarePacking/CubePacking/Seventeen.lean#L25)

```sh
# 19 cubes
bash verification/external/side-three-covers/verify.sh orientation

# 17 cubes, including the orientation check above
bash verification/external/side-three-covers/verify.sh
bash verification/external/oblique/verify.sh
```

The [subdivision guide](../verification/external/side-three-covers/README.md) maps each text witness to a Lean predicate. The [oblique checker](../verification/external/oblique/README.md) evaluates polynomial identities and coefficient bounds. The remaining four groups use the [geometric search guide](../verification/external/side-three/README.md), which lists the thirteen programs, their inputs and expected counts. Use Bash, C++17 with signed `__int128` and the undefined-behaviour sanitizer, and Python 3.9+ for the full run.

```sh
bash verification/external/side-three/verify.sh
python3 -m pip install z3-solver==4.15.4.0
dir=verification/external/side-three
for script in near tilted centres corners incidence; do python3 -IBu "$dir/$script.py" || exit 1; done
# Included in the full sixteen-cube replay above.
bash verification/external/sixteen/verify.sh forced-points
```

CI runs the four interval groups independently. [The continuous checks](../verification/external/side-three/README.md#continuous-reductions) also cover the near-horizontal estimates, signed views, junction cases and arrays passed to the searches. These inputs remain external to the [Lean theorem](../SquarePacking/CubePacking/Seventeen.lean).

### Twenty ordinary marks

The lower proof for the more restrictive family supplies both lower bounds. It uses the six planar tests with two axial intervals, and checks all 4,116 incidences against the [Lean definitions](../SquarePacking/Piercing/SideThree/Twenty/Profiles.lean). The [centre and chord proofs](../SquarePacking/Piercing/SideThree/Twenty/Boxes.lean) reduce the twenty-mark cover to five regions. All orientations in those regions are checked by interval subdivision. [Input table](../verification/external/twenty-marks/inputs.txt) · [Checks for each hypothesis](../verification/external/twenty-marks/README.md#what-lean-proves)

```sh
lake build SquarePacking.Piercing.SideThree.Twenty
python3 -m pip install z3-solver==4.15.4.0
dir=verification/external/twenty-marks
python3 -IBu "$dir/reduction.py"
python3 -IBu "$dir/cells.py"
lake env lean --run "$dir/Export.lean" --cells | python3 -IBu "$dir/cells.py" --compare
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
bash "$dir/verify.sh"
```

### Weighted planes

Run the [weighted-plane verifier](../verification/external/weighted-planes/README.md) with Bash and a C++17 compiler supporting signed `__int128` and the undefined-behaviour sanitizer.

```sh
bash verification/external/weighted-planes/verify.sh
```

To check that the supplied weights, first counts and search boxes agree with the Lean definitions, build the Lean module and compare the export in Bash.

```sh
set -o pipefail
dir=verification/external/weighted-planes
lake build SquarePacking.CubePacking.GridCover
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
```

A clean comparison prints no differences. The [workflow](../.github/workflows/verify.yml) runs the external traversal in its own job and the input comparison in the Lean job. The C++ run contributes to the mathematical argument for these five cases. It does not produce a Lean proof term.

### Square-containing sections

[LocalChecks.oneCube](../SquarePacking/CubePacking/SquareSections/LocalChecks.lean) derives `OneCubeBound` from the phase and box tests. Lean projects the [physical sections](../SquarePacking/CubePacking/SquareSections/Band.lean), integrates [affine supports](../SquarePacking/CubePacking/SquareSections/Supports.lean), applies both [square directions](../SquarePacking/CubePacking/Sections/SquareDirections.lean) and uses the [eight-corner theorem](../SquarePacking/CubePacking/SquareSections/IntegratedArea.lean). The [external inequalities](../verification/external/square-sections/arithmetic.py) check the endpoint fibers, support coefficients, depth estimates and rounding. [Counting](../SquarePacking/CubePacking/SquareSections/Counting.lean) uses one regular offset for every cube and plane.

```sh
set -o pipefail
dir=verification/external/square-sections
python3 -m pip install z3-solver==4.15.4.0
python3 -IBu "$dir/arithmetic.py"
lake build SquarePacking.CubePacking.SquareSections
lake env lean --run "$dir/Export.lean" | diff -u "$dir/weights.txt" -
sh "$dir/verify.sh"
```

Python and sanitized C++ each check 201 near-axis phases and the same 210,793-box tree. The runner compares both outputs in full. The direct comparisons and the interval from 117 use this cube argument. The stronger conclusions with planar inputs are listed individually in the catalog. [Replay and arithmetic](../verification/external/square-sections/README.md) · [Packing conclusions](finite-cube-packing.md#twenty-squares-from-114-cubes)

### Dimension seven

The [two-cube theorem](../SquarePacking/HypercubePacking/Seven.lean#L39) takes `Seven.AllocationCover` and `Seven.SimplexCover` as hypotheses. Lean proves that all the closed cells cover the required domains and that their vertex estimates suffice. The C++ programs perform the two traversals, including the outward-rounded arithmetic on the simplex vertices.

Run the [dimension-seven checks](../verification/external/dimension-seven/README.md) in Bash with the same compiler requirements as for weighted planes.

```sh
set -o pipefail
dir=verification/external/dimension-seven
lake build SquarePacking.HypercubePacking.Seven
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
bash "$dir/verify.sh"
```

The input comparison covers the allocation parameters, the 42 initial vertices, the depth budget and the quadratic factor. CI compares both implementations to the same [input file](../verification/external/dimension-seven/inputs.txt). The [arithmetic guide](../verification/external/dimension-seven/arithmetic.md) explains how the C++ leaf tests bound the expressions in Lean.

## Checking a side-three result on its own

Each result has its own import. For instance, `lake build SquarePacking.CubePacking.Nineteen` checks the 19-cube deduction without building the 17-cube assignment proof. Run the orientation check above for its finite input. Use [`SquarePacking.CubePacking.Finite`](../SquarePacking/CubePacking/Finite.lean) for all the finite Lean results together.

| Entry module under `SquarePacking.CubePacking` | Argument | Additional input |
| --- | --- | --- |
| [`TwentyTwo`](../SquarePacking/CubePacking/TwentyTwo.lean) | 21 points pierce every closed tile | None |
| [`Nineteen`](../SquarePacking/CubePacking/Nineteen.lean) | 42 marks of total weight 54 and a 43-mark variant | [Orientation cover](../verification/external/side-three-covers/README.md) |
| [`Seventeen`](../SquarePacking/CubePacking/Seventeen.lean) | Classification of tiles missing the edge midpoints and elimination of assignments | [Finite covers, oblique coefficients, `MotionTest` and `FiveGeometry`](../verification/external/side-three/proof.md#scope-of-verification) |
| [`Sixteen`](../SquarePacking/CubePacking/Sixteen.lean) | Forced common face, incidence exhaustion and the eleven-deletion bound | [Shared paths, assignment and cover checks plus `OwnershipChecks`, `BoardChecks` and `RowChecks`](../verification/external/sixteen/README.md#what-lean-proves) |

The [geometry modules](../SquarePacking/CubePacking/Geometry/) prove statements about orthogonal frames, disks and chords. [SideThree](../SquarePacking/CubePacking/SideThree/) contains the shared marks and their incidence estimates. A declaration’s namespace can differ from its import path. For instance, `SquarePacking.CubePacking.Seventeen.three_le_weight` belongs to [`SideThree.Classification`](../SquarePacking/CubePacking/SideThree/Classification.lean#L98). Its proof applies to a single closed tile.

## Optional generators

The [generator guide](../verification/generators/README.md) lists scripts that produce suggested subdivisions and resolution traces. The verification commands above check the subdivisions and coefficients. The Lean build checks the resolution traces. Running the generators replaces those files and is unnecessary for reproducing the proofs.

## Local links and Lean source references

Run `python3 -IB verification/markdown_links.py` to repeat the [local link check](../verification/markdown_links.py) from CI. It checks relative links, images, section headings and explicit anchors in the repository’s Markdown, including new files that Git does not ignore. It skips vendored and upstream pages and makes no network requests.

For a Lean declaration, link to its first line or the start of its doc comment. For example, [`minimumSide_lower`](../SquarePacking/StripMeasure.lean#L18) links to the comment. Use a code label to check the name as well as the line. A descriptive label such as “side bound” can still land on the wrong declaration after an edit. Use a line range for an excerpt from a proof.

## Markdown math on GitHub

Run `python3 -IB verification/markdown_math.py` to repeat the [formatting check](../verification/markdown_math.py) from CI. It skips vendored files and upstream copies.

Use `$...$` for simple expressions and [GitHub’s protected syntax](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions) for punctuation that Markdown can consume, as in ``$`1\,000`$``. Use `\mathrm{dist}` for upright names and `\lvert`, `\rvert` for absolute values in tables. Put display equations in fenced `math` blocks without dollar signs. Use `\lbrace` and `\rbrace` for visible braces, and `\quad` for a wide space. Keep long formulas in separate blocks when they can stand alone. The checker catches fragile escapes and mismatched environments. It does not render the page.
