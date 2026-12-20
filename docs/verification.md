# Verifying the results

[Project overview](../README.md) · [Lean library](lean.md) · [Finite cube results](../results/finite-cube-packing.md) · [Continuous integration](../.github/workflows/verify.yml)

The [results pages](../README.md#results) state the mathematical conclusions. For example, in the proposed 16-cube proof the Lean kernel checks 194 incidence patterns, and the theorem about actual packings takes four geometric inputs. To check a result, read its theorem statement alongside the proof and the external computations that supply its inputs. [16-cube Lean statement](../SquarePacking/CubePacking/Sixteen.lean) · [Input-by-input guide](../verification/external/sixteen/README.md#what-lean-proves)

| Example | What Lean proves | Other evidence or inputs |
|---|---|---|
| [Half-integer growth](../SquarePacking/WastedSpace.lean#L32) | Matching lower and upper bounds with exponent $3/5$, also for any fixed nonzero fractional part | The [three-orientation construction](../SquarePacking/WastedSpace/Orientations.lean#L150) supplies the upper bound in Lean. |
| [Adding squares to a grid](../results/square-packing.md#adding-squares-to-a-grid) | Both bounds of order $k^{-2/5}+m/k$ for $1\le m\le k$ and the exact grid plateau | The [upper bound](../SquarePacking/WastedSpace/OrientationThreshold.lean#L182) uses at most three orientations. [Proof guide](wasted-space.md#adding-squares-to-a-grid) |
| [Orientations and tilt](../results/orientations.md#verification) | All three waste orders away from integers, sharp two-orientation waste on both sides of integers, strict compression and prescribed deletions with two orientations, fixed angles, [extra tiles for every orientation budget](wasted-space.md#adding-tiles-with-one-or-two-orientations), counts with [two](wasted-space.md#counting-the-two-orientations) and [three orientations](wasted-space.md#counting-the-three-orientations), [simultaneous populations away from integers](wasted-space.md#two-inclination-intervals), [both counts above a grid](wasted-space.md#tilted-tiles-above-a-grid) down to one extra tile, [the fourth inclination](wasted-space.md#when-a-fourth-inclination-is-necessary), [matching examples for the populations and tail](wasted-space.md#constructing-the-populations) and the [explicit signed margin](wasted-space.md#the-explicit-tile-margin) | The packing estimates use the smaller cutoff for the weak sign. [Exact examples](#orientations-and-tilt) test the block geometry and signed weight. |
| [Sharp $25/4$ minimum](../results/square-packing.md#how-little-can-half-a-unit-cost) | Measure counting, local region reduction, rectangle bounds, sharpness and the signed wall-shift estimate for the fine field | [Six finite measures and periodic fields](#finite-squares-and-half-integer-rectangles) supply budgets and local coverage. |
| [Six deletions](../results/square-packing.md#six-deletions-from-a-square-grid) | Strict enlargement, selector counting, wall budget, cap geometry, area measures, local reduction and the square and cubic deductions | [Finite boards, wall and corner checks](#six-deletions) with the paper’s array comparisons. The cube transfer adds the half-strip check. Sides 5–8 use [weighted planes](#weighted-planes). |
| [Seven deletions](../results/square-packing.md#seven-deletions-from-a-square-grid) | Boundary ownership, the limit on shared selector charge, rotation after enlargement, compensation and the eight deductions | [Eight finite calculations](#seven-deletions) and the paper’s geometric interpretation of the fields and local checks |
| [Grid comparison](../results/square-packing.md#when-can-a-packing-beat-the-grid) | Strict waste above five and the exact threshold from the finite inequalities | Twelve local measures and [32 cited bounds](../verification/external/square-packing/data/survey.csv) |
| [Göbel packings](../results/square-packing.md#local-optimality-of-staircase-packings) | Row selection, local obstruction with layers and endpoint rigidity on the selected tiles | No computation. The [paper](../papers/thirteen-squares-that-prevent-compression.pdf) also gives the construction, sliding and exceptional motion. |
| [Two-face transfer](../SquarePacking/CubePacking/Transfer.lean) | The orientation check implies the finite deletion bound and the real-side waste comparison. The cap estimate is analytic. | [Exact integer check](../verification/external/two-face/README.md) |
| [Six-face transfer](../SquarePacking/CubePacking/SixFace.lean) | Each accepted tree implies the corresponding wall estimate and deletion bound. | [Two rational checks](../verification/external/six-face/README.md) |
| [22 cubes](../results/finite-cube-packing.md#why-22-cubes-need-side-three) | Exact minimum side three via the [21-point argument](../SquarePacking/Piercing/Finite.lean) | None |
| [19 cubes](../results/finite-cube-packing.md#why-19-cubes-need-side-three) | The orientation cover implies the [42-mark budget](../SquarePacking/CubePacking/SideThree/Weight.lean) and the minimum side. | [Orientation subdivision](../verification/external/side-three-covers/README.md) |
| [Small cube counts](../results/finite-cube-packing.md#small-counts-and-the-first-cube-beyond-a-grid) | Exact sides for 2–10 cubes and lower bounds for 12, 28 and 65 | Lean checks both the [two-layer packing and the lower bounds](../SquarePacking/CubePacking/SmallCounts.lean). |
| [Piercing and unavoidable sets](../results/unavoidable-sets.md) | The jump from 8 to 11, larger grid bounds, packing transfers and the finite and periodic characterizations of density | The [side-two centre theorem through dimension seven](../SquarePacking/Piercing/Center.lean#L28) uses two external cover checks. |
| [Fractional piercing at side three](../results/unavoidable-sets.md#fractional-piercing-at-side-three) | Dual averaging for finite Borel measures, the eleven-hit prism estimate and both lower bounds from the incidence table | The [paper](../papers/fractional-piercing-at-side-three.pdf) proves the moving-cube incidence estimates. The 42-mark upper bound uses the orientation check for 19 cubes. |
| [Twenty ordinary marks](../results/unavoidable-sets.md#twenty-marks-at-side-three) | Two-face escape, distinct physical marks, and $\tau_3(3)=20$ from the layout reduction, centre reduction and five regional bounds | [Geometric arguments and integer replays](../verification/external/twenty-marks/README.md) for unrestricted orientations and the case of a coordinate-parallel edge |
| [Planar piercing](../results/piercing-density.md#piercing-unit-squares-in-the-plane) | $\rho_2=2/\sqrt3$, the integer-side interior limit, finite bounds and [periodic uniqueness](../SquarePacking/Piercing/Planar.lean#L59) | Lean constructs the [periodic faces](../SquarePacking/Piercing/Planar.lean#L24), proves the induced Euler inequality and verifies the triangle estimates. No external calculations are needed. |
| [Twenty squares from 114 cubes](../results/finite-cube-packing.md#twenty-squares-from-114-cubes) | A common plane, an inscribed planar packing and the cube bounds from the one-cube estimate | [Two exact-arithmetic replays](#square-containing-sections) and the separate planar inputs at 21 and 20 squares |
| [Weighted planes at sides 4–8](../results/finite-cube-packing.md#weighted-parallel-planes) | A rational cover for a given side implies its entire interval of exact minimum sides | The [external C++ verifier](../verification/external/weighted-planes/README.md) checks the five finite covers. These results are computer-assisted. |
| [Two hypercubes through dimension seven](../results/hypercube-packing.md#two-cubes-through-dimension-seven) | Two finite covers imply the centre theorem and $s_d(n)=2$ for $1\le d\le7$ and $2\le n\le 2^d$ | [Two C++ programs](../verification/external/dimension-seven/README.md) check the allocation and simplex covers. The [uniform bound in all dimensions](../SquarePacking/HypercubePacking/CommonBall.lean#L156) needs neither input. |
| [17 cubes](../verification/external/side-three/proof.md#scope-of-verification) | Counting, resolution traces and the deduction of the interval $17\le n\le27$ from the geometric and finite inputs | [Five subdivisions](../verification/external/side-three-covers/README.md), [oblique certificates](../verification/external/oblique/README.md), [four groups of searches](../verification/external/side-three/README.md) and accompanying mathematical arguments |
| [16 cubes](../results/finite-cube-packing.md#sixteen-cubes-and-the-common-face) | Common-face deduction, triangle containment, census of 194 incidence patterns and the interval $16\le n\le27$ under the stated inputs | [Ownership reduction](../verification/external/sixteen/ownership.md), [local assignments and exclusions](../verification/external/sixteen/common-face.md) in the proposed computer-assisted proof |
| [Cubic waste](../results/cubic-asymptotics.md#wasted-volume-at-real-side-lengths) | Upper bound with exponent $3/2$ at every real side $L\ge1$ | The matching lower estimate uses a boundary phase inequality still assumed in Lean. |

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

- [Imports.lean](../verification/Imports.lean) reads the source headers. It checks that the root reaches every project module and that the finite transfer proofs and certificate checkers retain their [independent builds](lean.md#following-the-two-cube-transfers). It also checks which side-three subdivisions the 19- and 22-cube proofs can import.
- [Axioms.lean](../verification/Axioms.lean) checks the axiom dependencies of selected theorems against the expected lists.
- [Signatures.lean](../verification/Signatures.lean) uses representative public theorems with their advertised inputs. An added assumption would break the corresponding example.
- [replay.sh](../verification/replay.sh) replays the project modules and Daniel’s vendored staircase and above-integer proofs through Lean’s kernel in fresh processes.

For a smaller build, use `lake build SquarePacking.CubePacking.Finite` for the finite cube results or `lake build SquarePacking.CubePacking.GridCover` for the weighted-plane reduction alone. The [piercing library](../SquarePacking/Piercing.lean) builds with `lake build SquarePacking.Piercing`. The following targets check individual results.

```sh
lake build SquarePacking.Finite
lake build SquarePacking.WastedSpace.GridThreshold
lake build SquarePacking.Piercing.Eleven
lake build SquarePacking.Piercing.Steps
lake build SquarePacking.Piercing.Planar
lake build SquarePacking.CubePacking.SmallCounts
```

### Fractional piercing at side three

Build the lower bounds alone with `lake build SquarePacking.Piercing.SideThree.FractionalLower`. The averaging theorem applies to any finite family of moving tiles in any dimension. At side three Lean checks the two rotated prism sections, the exceptional bound of eleven hits, the eight rows of the incidence table and the two weight totals. Each lower bound assumes `OrbitGeometry` for its own family. This states that the cubes fit and that the hit counts at each fixed point eventually obey a row of the table. The paper constructs the families in centred coordinates and proves those boundary estimates. Translating by $(3/2,3/2,3/2)$ gives the library’s container. [Averaging](../SquarePacking/Piercing/Fractional/Averaging.lean) · [Prism calculation](../SquarePacking/Piercing/SideThree/Prisms.lean) · [Geometric hypothesis and deductions](../SquarePacking/Piercing/SideThree/FractionalLower.lean) · [Paper](../papers/fractional-piercing-at-side-three.pdf)

For the interval with both endpoints, build `lake build SquarePacking.Piercing.SideThree`. The upper bound has its own geometric input, supplied by the 42-mark orientation subdivision. Replay it with `bash verification/external/side-three-covers/verify.sh orientation`. The expected count is 2,481 leaves. [Interval theorem](../SquarePacking/Piercing/SideThree.lean) · [Orientation witness](../verification/external/side-three-covers/README.md)

## External computation

The programs below run separately from the kernel. For each mixed proof, check both the Lean deduction and the external inputs it names. The compiled Lean programs use the same arithmetic definitions as the proofs. Their exit status records the result of an execution. It adds no theorem, axiom or global instance to the library.

### Orientations and tilt

Run the Lean proofs and the [finite examples](../verification/external/orientations/README.md) separately. The Python scripts require Python 3.10 or later and use only the standard library.

```sh
lake build SquarePacking.WastedSpace.OrientationThreshold SquarePacking.WastedSpace.TwoOrientations
lake build SquarePacking.WastedSpace.FixedOrientations SquarePacking.WastedSpace.TiltCounts
lake build SquarePacking.WastedSpace.Chords SquarePacking.WastedSpace.TwoOrientationLower
lake build SquarePacking.WastedSpace.TwoOrientationAbove SquarePacking.WastedSpace.TwoOrientationBelow
lake build SquarePacking.WastedSpace.TiltScales SquarePacking.WastedSpace.GridThreshold.StrictSign
python3 -IBu verification/external/orientations/block.py
python3 -IBu verification/external/orientations/signed_margin.py
```

The default runs test 33 whole staircase blocks and 960 signed margins plus three normalization identities. These examples illustrate the two geometric arguments. No Lean proof assumes that a test run succeeds.

### Finite squares and half-integer rectangles

Use Bash, Python 3.10+ and a C++17 compiler with signed `__int128` and the undefined-behavior sanitizer. The [checker](../verification/external/square-packing/README.md) reads rational witnesses without downloading data or running a solver. For the full external calculation run

```sh
bash verification/external/square-packing/verify.sh
```

| To check | Run after `dir=verification/external/square-packing` |
| --- | --- |
| $P(6.5)=36$ | `bash "$dir/verify.sh" finite --n 37` |
| $W(k+1/2)\ge25/4$ for all $k\ge6$ | `bash "$dir/verify.sh" finite --n 37 51 67 85 105 127` and `bash "$dir/verify.sh" half` |
| The finer rectangle bound and $1/(84L)$ gain | `bash "$dir/verify.sh" rectangles` |
| The twelve local boards used for the grid comparison | `bash "$dir/verify.sh" finite --n 37 42 50 51 65 66 67 74 83 84 85 93` |
| All fifteen endpoints in the original table | `bash "$dir/verify.sh" finite` |

A covering measure with mass below $n$ gives $s(n)>L$. The periodic argument reduces coverage to the center, a wall or a corner. The external checks supply the budgets and test tiles at the corners and walls. [Measure bound](../SquarePacking/Finite/Measure.lean) · [Coverage reduction](../SquarePacking/Finite/Periodic.lean)

Lean reads the same `field16.txt` as the external verifier. It proves the weight on each open mesh cell, the unit lower bound in the central rectangle and the cell bounds for the two wall envelopes. The replay below checks the integer mass sums on sides $16.5$ and $17.5$, the four-supplement overlap, and the exact maximum of the aligned 23-cell sums. [Fine density](../SquarePacking/Finite/FineGrid.lean) · [Cell bounds](../SquarePacking/Finite/FineGrid/Cells.lean) · [Numerical replay](../verification/external/square-packing/CheckFineGrid.lean)

```sh
lake build SquarePacking.Finite.Envelope
lake env lean --run verification/external/square-packing/CheckFineGrid.lean
```

For $L=k+1/2$, `FineGrid.wallGains` takes only $k\ge16$. It bounds the fine mass gained by either signed coordinate clamp by $B|t|$, where $B=649050539567/32000000000$. Each new chord has length at most $|t|$. Wall contact puts the translated square within depth $\sqrt2$, and its tangential projection fits inside a $23/16$ window. Lean integrates the chord bound against the wall profile on that window. [Chord geometry](../SquarePacking/Finite/Clamping/Chords.lean) · [Mass estimate](../SquarePacking/Finite/FineGrid/Shift.lean) · [Wall-gain theorem](../SquarePacking/Finite/FineGrid/Windows.lean)

Between neighboring mesh positions the window integral is a linear interpolation of their aligned sums. Every aligned run on a half-integer board occurs on the 280-cell strip with three interior periods, including runs from the 264-cell board. The kernel checks all 258 aligned sums and checks the 280 cell weights against both coordinate profiles. The separate replay above also finds the exact maximum on each strip. [Period reduction](../SquarePacking/Finite/FineGrid/Periods.lean) · [Kernel certificate](../SquarePacking/Finite/FineGrid/Certificate.lean) · [Interpolation](../SquarePacking/Finite/FineGrid/Windows.lean)

The strengthened packing theorem `minimumSide_half_integer_gain_of_fineGrid` takes the local field certificate for this one board. Lean supplies its central bound. The total mass and the corner and one-wall coverage hypotheses still use the external checks and their interpretation for the assembled field. The basic $25/4$ bound and $P(6.5)=36$ have separate proofs. [Enlargement](../SquarePacking/Finite/Envelope.lean) · [Local field](../SquarePacking/Finite/Periodic.lean) · [Basic half-integer results](../SquarePacking/Finite/HalfIntegers.lean)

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

Use Python 3.10+ and a C++17 compiler supporting signed `__int128` and the undefined-behavior sanitizer. From the repository root run

```sh
set -o pipefail
dir=verification/external/six-deletions
python3 -IBu "$dir/all.py"
lake build SquarePacking.CubePacking.SevenDeletions
python3 -IBu "$dir/all.py" --inputs | diff -u "$dir/inputs.txt" -
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
lake exe checkSixFace
```

The [full replay](../verification/external/six-deletions/README.md) checks both tilt ranges, the axis cases, the finite certificates and four obstructions to retaining specified corner weights. For $s(75)=9$ it runs [two C++ checks](../verification/external/six-deletions/README.md#side-nine) on the same data. Each threshold suffices. The [Lean export](../verification/external/six-deletions/Export.lean) independently decodes the uniform seeds, tests the finite sums and recomputes the side-nine line and selector costs. The two comparisons check the numerical data shared with Lean.

The last command supplies the half-strip input for the cube corollary at $k\ge9$. To extend the cubic interval to $k\ge5$, also run the [weighted-plane checks](#weighted-planes).

The [Lean reduction](../SquarePacking/Finite/SixDeletions/Coverage.lean) uses the [paper’s](../papers/six-deletions-from-a-square-grid.pdf) comparison of the line arrays with the reference corner and wall. Lean proves the cap estimate and constructs the area measures. The line-array interpretation, the comparison and the correctness of the external interpolation checks remain outside Lean. At sides 6–9 the [extension bound](../SquarePacking/Finite/SixDeletions/Obstruction.lean) takes the separated probes and their one-sided deficit limits as inputs. It rules out keeping specific corner weights.

At side nine the new certificate changes those weights and adds selectors. Lean proves that [directional selectors](../SquarePacking/Finite/StrictCover.lean) can pay at most once on disjoint closed tiles, then checks both strict budget inequalities. The reduction to finitely many directions and the coverage of all positions and angles remain external.

### Seven deletions

The [finite results](../results/square-packing.md#seven-deletions-from-a-square-grid) cover $k^2-7$ tiles for $7\le k\le14$. Each count has its own field. Run the checks from the repository root with GCC, OpenMP and Python 3.

```sh
dir=verification/external/seven-deletions
lake build SquarePacking.Finite.SevenDeletions
python3 -IBu "$dir/check.py" --inputs | diff -u "$dir/inputs.txt" -
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
bash "$dir/verify.sh"
```

The comparisons check all eight sizes, thresholds, rounded costs and residual allowances. The last command recomputes the geometric bounds for every board. Append a tile count such as `114` for a single result or `small` for the four strict bounds. [Instructions and source notices](../verification/external/seven-deletions/README.md)

The [Lean proofs](../SquarePacking/Finite/SevenDeletions.lean) handle contact by [one-sided ownership](../SquarePacking/Finite/SevenDeletions/Boundary.lean) for $42$, $57$ and $74$ squares. For $93$ squares, the [endpoint lemma](../SquarePacking/Finite/SevenDeletions/Contact.lean) proves that the mass claimed by several perturbed tiles tends to zero. The field must charge each tilted tile at least $997\,866\,000$ ticks, cost at most $92\,801\,065\,491$ ticks and give zero mass to each level of an oblique projection. The last property follows because the projection varies with nonzero slope along each parameter line.

At side eleven Lean also proves that the graph conditions limit each neighbor to two requests and that the residual groups cost $2\,607\,456$ ticks in total. The [paper](../papers/seven-deletions-from-a-square-grid.pdf) explains the passage from the integer checks to the geometric hypotheses. The field construction, coverage of the continuous placement space, disk tests and construction of compensation data remain external.

### Finite transfers from the plane

```sh
lake build SquarePacking.CubePacking.Transfer SquarePacking.CubePacking.WastedVolume
lake exe checkTwoFace

lake build SquarePacking.CubePacking.SixFace
lake exe checkSixFace
```

The [two-face checker](../verification/external/two-face/README.md) tests `Dichotomy.Covered` by recursive subdivision. The [six-face checker](../verification/external/six-face/README.md) validates one tree for each `SixFace.Replay` hypothesis. Lean proves the implications for all real orientations. The general hypercube comparison with an unspecified positive constant is independent of these computations.

### Side three

For **16 cubes**, the full replay includes the earlier side-three checks, followed by the midpoint ownership reductions and the common-face cases. The shorter replay starts with two independent enumerations of the 194 patterns and runs the four groups of new geometric checks. Both commands compare the results with the recorded outputs. [16-cube verification guide](../verification/external/sixteen/README.md)

```sh
lake build SquarePacking.CubePacking.Sixteen
bash verification/external/sixteen/verify.sh all

# Just the new enumeration and geometric checks
bash verification/external/sixteen/verify.sh new
```

For **19 cubes** only the orientation subdivision is needed. For **17 cubes** use all five subdivisions, the oblique coefficients and the four groups of geometric searches. Its Lean theorem takes four geometric inputs in addition to six certificate hypotheses. For **22 cubes** the Lean proof suffices. [17-cube theorem](../SquarePacking/CubePacking/Seventeen.lean#L51) · [Certificate hypotheses](../SquarePacking/CubePacking/Seventeen.lean#L24)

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
```

CI runs the four groups independently. The [Lean statements](../verification/external/side-three/proof.md#scope-of-verification) retain the geometric hypotheses. An exact match of the traversal counts checks reproducibility. It cannot verify the reduction from all admissible cubes to the tested cases.

### Twenty ordinary marks

The lower-bound checks enumerate necessary mark and edge labels for a 19-point hitting set. Two independent enumerations use unrestricted tiles. A third uses only tiles with a coordinate-parallel edge. For the twenty-mark cover, the 30-leaf test handles that restricted family. For arbitrary orientations the replay checks the chord and centre estimates and the five final searches. The axial, centre and orientation checks read the same marks. The latter two also read the same five centre regions. [Input table](../verification/external/twenty-marks/inputs.txt) · [Counts and proof boundary](../verification/external/twenty-marks/README.md)

```sh
lake build SquarePacking.Piercing.SideThree.Twenty
bash verification/external/twenty-marks/verify.sh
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

The local hypothesis `OneCubeBound` charges each cube in a slab of height five for both section area and inscribed squares. Lean checks the 74-row table and its fourteen bonus heights, proves that one vertical offset works for the whole packing, and derives the common-plane count. It also proves convexity and monotonicity of the integrated area function and reduces the resulting box test to eight corners. The paper relates that function to section area, derives the square tests and justifies the outward rounding used by the programs. [One-cube statement and counting](../SquarePacking/CubePacking/SquareSections/Counting.lean) · [Corner theorem](../SquarePacking/CubePacking/SquareSections/IntegratedArea.lean) · [Paper](../papers/twenty-squares-from-114-cubes.pdf)

```sh
set -o pipefail
dir=verification/external/square-sections
lake build SquarePacking.CubePacking.SquareSections
lake env lean --run "$dir/Export.lean" | diff -u "$dir/weights.txt" -
sh "$dir/verify.sh"
```

Python and sanitized C++ each check 201 near-axis phases and the same 210,793-box tree. The runner compares both outputs in full. The direct comparisons and the interval from 117 use this cube argument. The stronger conclusions with planar inputs are listed individually in the catalog. [Replay and arithmetic](../verification/external/square-sections/README.md) · [Packing conclusions](../results/finite-cube-packing.md#twenty-squares-from-114-cubes)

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
| [`Sixteen`](../SquarePacking/CubePacking/Sixteen.lean) | Forced common face, incidence exhaustion and the eleven-deletion bound | [`OwnerReduction`, `FaceTests`, `AssignmentRules` and `LocalTests`](../verification/external/sixteen/README.md#what-lean-proves) |

The [geometry modules](../SquarePacking/CubePacking/Geometry/) prove statements about orthogonal frames, disks and chords. [SideThree](../SquarePacking/CubePacking/SideThree/) contains the shared marks and their incidence estimates. A declaration’s namespace can differ from its import path. For instance, `SquarePacking.CubePacking.Seventeen.three_le_weight` belongs to [`SideThree.Classification`](../SquarePacking/CubePacking/SideThree/Classification.lean#L98). Its proof applies to a single closed tile.

## Optional generators

The [generator guide](../verification/generators/README.md) lists scripts that produce suggested subdivisions and resolution traces. The verification commands above check the subdivisions and coefficients. The Lean build checks the resolution traces. Running the generators replaces those files and is unnecessary for reproducing the proofs.
