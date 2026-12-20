# Navigating the Lean library

[Results](../README.md) · [Build and verify](verification.md) · [All imports](../SquarePacking.lean)

For formalized results, the [subject pages](../README.md#results) link to the relevant declarations. Start with a theorem to see its hypotheses, then follow the imports to the proof. A module name also gives a Lake target. For example, the two finite six-face bounds can be checked on their own.

```sh
lake build SquarePacking.CubePacking.SixFace
lake exe checkSixFace
```

## Where the theorems live

| Question | Start with | Proof ingredients |
|---|---|---|
| How much area is wasted? | [WastedSpace](../SquarePacking/WastedSpace.lean) | [Geometry](../SquarePacking/Geometry/), [Transport](../SquarePacking/Transport/) and [Fourier](../SquarePacking/Fourier/) are shared with the deletion argument. See the [proof guide](wasted-space.md). |
| How many orientations suffice? | [Orientations](../SquarePacking/WastedSpace/Orientations.lean) | [Staircase construction](../SquarePacking/WastedSpace/Staircase.lean), [fixed angles](../SquarePacking/WastedSpace/FixedOrientations.lean), [chord bounds](../SquarePacking/WastedSpace/Chords.lean) and the [two-orientation lower bound](../SquarePacking/WastedSpace/TwoOrientationLower.lean). |
| What happens near an integer? | [TwoOrientationAbove](../SquarePacking/WastedSpace/TwoOrientationAbove.lean) and [TwoOrientationBelow](../SquarePacking/WastedSpace/TwoOrientationBelow.lean) | Sharp waste laws with two orientations, strict compression and prescribed deletions. See [bounded inclinations](../SquarePacking/WastedSpace/BoundedTilt/Energy.lean), [middle-height estimates](../SquarePacking/WastedSpace/TwoOrientationBelow/Height.lean), and [constructions](../SquarePacking/WastedSpace/TwoOrientations.lean). |
| When does an extra tile fit with a fixed number of orientations? | [OrientationThreshold](../SquarePacking/WastedSpace/OrientationThreshold.lean) | Matching bounds for every orientation budget and exact grid intervals for one and two angles. See [two small orientations](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean), [necessary maximum tilt](../SquarePacking/WastedSpace/OrientationThreshold/Cap.lean) and the [proof guide](wasted-space.md#adding-tiles-with-one-or-two-orientations). |
| How many tiles must turn? | [TiltCounts](../SquarePacking/WastedSpace/TiltCounts.lean) | [TiltScales](../SquarePacking/WastedSpace/TiltScales.lean) gives a general lower bound on the greatest tilt and counts for [two](wasted-space.md#counting-the-two-orientations) and [three orientations](wasted-space.md#counting-the-three-orientations). It also proves [simultaneous populations](wasted-space.md#two-inclination-intervals), [both counts down to one extra tile](wasted-space.md#tilted-tiles-above-a-grid) and [when a fourth inclination is necessary](wasted-space.md#when-a-fourth-inclination-is-necessary). [StrictSign](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean) proves the [explicit tile margin](wasted-space.md#the-explicit-tile-margin) and [packing estimates](wasted-space.md#summing-over-a-packing). |
| Which counts can occur? | [Matching](../SquarePacking/WastedSpace/TiltScales/Matching.lean) and [TailSharpness](../SquarePacking/WastedSpace/TiltScales/TailSharpness.lean) | [Prescribing populations](wasted-space.md#constructing-the-populations) with three orientations, including exactly one extra tile, and attaining the upper tail with four or five orientations. |
| How much must an integer square grow to hold one more tile? | [GridThreshold](../SquarePacking/WastedSpace/GridThreshold.lean) | [Daniel’s lower bound](../vendor/evand/above-int/AboveInt/SqrtAboveInteger.lean), [tile and packing estimates](../SquarePacking/WastedSpace/GridThreshold/), and the [proof of the two-fifths lower bound and grid plateau](wasted-space.md#adding-squares-to-a-grid) |
| What is the sharp half-integer minimum? | [Half-integers](../SquarePacking/Finite/HalfIntegers.lean) | [Measure bound](../SquarePacking/Finite/Measure.lean), [periodic regions](../SquarePacking/Finite/Periodic.lean), [rectangles](../SquarePacking/Finite/Rectangles.lean) and [enlargement](../SquarePacking/Finite/Envelope.lean) |
| When does beating the grid cost more than five? | [Grid](../SquarePacking/Finite/Grid.lean) | [Local certificates and cited bounds](../SquarePacking/Finite/Endpoints.lean) |
| Which tiles prevent local compression? | [Göbel packings](../SquarePacking/Finite/Goebel.lean) | [Diagonal chords](../SquarePacking/Finite/Goebel/Segment.lean) and [staircase rows](../SquarePacking/Finite/Goebel/Elbow.lean) |
| Can six deletions suffice? | [SixDeletions](../SquarePacking/Finite/SixDeletions.lean) | [Closed-tile counting](../SquarePacking/Finite/StrictCover.lean), [uniform rectangle proof](../SquarePacking/Finite/SixDeletions/) and [seven cubic deletions](../SquarePacking/CubePacking/SevenDeletions.lean) |
| What happens after seven deletions at sides 7–14? | [SevenDeletions](../SquarePacking/Finite/SevenDeletions.lean) | [One-sided limits](../SquarePacking/Finite/SevenDeletions/Boundary.lean), [selector contacts](../SquarePacking/Finite/SevenDeletions/Contact.lean), [charges](../SquarePacking/Finite/SevenDeletions/Charge.lean), [rotation after enlargement](../SquarePacking/Finite/SevenDeletions/Tilt.lean) and [neighbor compensation](../SquarePacking/Finite/SevenDeletions/Compensation.lean) |
| When can a square grid shrink? | [Deficiency](../SquarePacking/Deficiency.lean) | [Compression](../SquarePacking/Deficiency/Compression.lean) and [chord counting](../SquarePacking/Deficiency/ChordCounting.lean). |
| What does the strip measure imply? | [StripMeasure](../SquarePacking/StripMeasure.lean) | A separate [planar measure argument](../SquarePacking/StripMeasure/). |
| Which cube counts force a given side? | [CubePacking.Finite](../SquarePacking/CubePacking/Finite.lean) | [Common geometry](../SquarePacking/CubePacking/Geometry/), [side-three estimates](../SquarePacking/CubePacking/SideThree/), [weighted planes](../SquarePacking/CubePacking/GridCover.lean) and [square-containing sections](../SquarePacking/CubePacking/SquareSections.lean). Each side-three count has its own [build target](verification.md#checking-a-side-three-result-on-its-own). |
| How do planar bounds transfer to cubes? | [CubePacking](../SquarePacking/CubePacking.lean) | Two independent finite arguments, detailed below. |
| How many cubes force side three? | [Finite cube packings](../SquarePacking/CubePacking/Finite.lean) | The [16-cube proof](../SquarePacking/CubePacking/Sixteen.lean) takes four geometric inputs. Each of the [earlier results](verification.md#checking-a-side-three-result-on-its-own) also has a separate import. |
| What happens at large cubic side lengths? | [CubePacking.Asymptotics](../SquarePacking/CubePacking/Asymptotics.lean) | [Direct construction](../SquarePacking/CubePacking/CubicWaste.lean), [shells](../SquarePacking/CubePacking/Asymptotics/Shell.lean) and [analytic estimates](../results/cubic-asymptotics.md#lean-verification-of-the-cubic-asymptotics). |
| Which results hold in other dimensions? | [HypercubePacking](../SquarePacking/HypercubePacking.lean) | [One deletion](../SquarePacking/HypercubePacking/OneDeletion.lean), [common ball](../SquarePacking/HypercubePacking/CommonBall.lean), [dimension seven](../SquarePacking/HypercubePacking/Seven.lean) and [growth in dimension](../SquarePacking/HypercubePacking/DimensionLimit.lean). |
| Which point sets meet every tile? | [Piercing](../SquarePacking/Piercing.lean) | [Finite weights](../SquarePacking/Piercing/Finite.lean), [twenty ordinary marks](../SquarePacking/Piercing/SideThree/Twenty.lean), [fractional bounds at side three](../SquarePacking/Piercing/SideThree.lean), [limiting density](../SquarePacking/Piercing/Density.lean) and [sharp planar theorem](../SquarePacking/Piercing/Planar.lean). |

## Checking the finite square results

`lake build SquarePacking.Finite` builds the [five branches](../SquarePacking/Finite.lean) together. For a smaller build choose `SquarePacking.Finite.Goebel`, `SquarePacking.Finite.Grid`, `SquarePacking.Finite.HalfIntegers`, `SquarePacking.Finite.SixDeletions` or `SquarePacking.Finite.SevenDeletions`. The Göbel proof uses only the geometric hypotheses on the selected tiles. The half-integer theorem takes six board certificates and one periodic density hypothesis.

The grid theorems take `GridCertificates` for twelve local boards and `CitedBounds` for 32 survey inequalities. Callers with the full fifteen-board `Certificates` can pass it directly. Lean applies `Certificates.grid` to select the twelve boards. [Grid certificates](../SquarePacking/Finite/Endpoints.lean#L50) · [Verification guide](verification.md#finite-squares-and-half-integer-rectangles)

For six deletions, [`Uniform`](../SquarePacking/Finite/SixDeletions/Coverage.lean) packages the local checks, the finite array sums and the comparison with the two reference measures. It suffices on its own for every integer rectangle with both sides at least 14. [`FiniteChecks`](../SquarePacking/Finite/SixDeletions.lean) covers sides 9–13. The [cubic deductions](../SquarePacking/CubePacking/SevenDeletions.lean) keep the half-strip transfer separate from the weighted-plane bounds.

| Result | Lean declaration | Inputs |
| --- | --- | --- |
| $s(75)=9$ | `Finite.minimumSide_75` | `nine.Certified` or `nineCross.Certified` |
| $s_3(722)=9$ | `CubePacking.minimumSide_722` | Either side-nine check and the half-strip cover |
| $s(k^2-6)=k$ for $k\ge9$ | `Finite.minimumSide_six_deletions` | `Uniform` and `FiniteChecks` |
| $s_3(n)=k$ for $k^3-7\le n\le k^3$, $k\ge9$ | `CubePacking.minimumSide_seven_deletions_interval` | The square family and the half-strip cover |
| The same cube interval for $k\ge5$ | `CubePacking.minimumSide_seven_deletions_interval_of_five` | The preceding inputs and `GridPlanes.CoversFiveToEight` |

The [seven-deletion module](../SquarePacking/Finite/SevenDeletions.lean) has one theorem per board. The names use the tile count. For $93$ squares, `Finite.minimumSide_93` takes `ten.Endpoint` and gives $9.975<s(93)$. The proof combines [separating projections](../SquarePacking/Finite/SevenDeletions/Projection.lean), [inward perturbations](../SquarePacking/Finite/SevenDeletions/Perturbation.lean) and [the limit on shared charge](../SquarePacking/Finite/SevenDeletions/Contact.lean).

The first equality is `Finite.minimumSide_114`. `Finite.minimumSide_seven_deletions` combines the four exact results for $11\le k\le14$. Its `ExactChecks` consists of `NeighborChecks` at side eleven and the three single-tile covers at sides twelve through fourteen. [External inputs and budgets](verification.md#seven-deletions)

## Following the two cube transfers

Both arguments use the [geometry of plane sections](../SquarePacking/CubePacking/Sections/). They count different layers of a packing.

- **Two opposite faces.** [Dichotomy](../SquarePacking/CubePacking/Dichotomy.lean) gives a geometric alternative for one tile at a wall. [Transfer](../SquarePacking/CubePacking/Transfer.lean) turns it into a deletion bound. [WastedVolume](../SquarePacking/CubePacking/WastedVolume.lean) uses the same alternative at real side lengths.
- **Six faces.** [SixFace](../SquarePacking/CubePacking/SixFace.lean) combines the wall inequalities and [corner count](../SquarePacking/CubePacking/SixFace/Counting.lean). A [planar obstruction with $j\ge2$ deletions](../SquarePacking/CubePacking/SixFace.lean#L76) yields a cubic obstruction with $j+1$ deletions.

For instance, the six-face [certificate checker](../SquarePacking/CubePacking/SixFace/Certificate.lean) uses [rational arithmetic](../SquarePacking/CubePacking/SixFace/Arithmetic.lean) to check a subdivision of the orientation domain. [Soundness](../SquarePacking/CubePacking/SixFace/Soundness.lean) proves why the tests cover the geometric alternatives. The [compiled checker](../verification/external/six-face/README.md) evaluates the tests on the supplied trees. The [two-face program](../verification/external/two-face/README.md) subdivides its own boxes. Both checker results appear as explicit hypotheses. The [verification guide](verification.md#external-computation) also explains the side-three cover classes, which have no global instances.

## Adding or moving a proof

Use a short topic module for the theorem statements. Put intermediate proofs in its subdirectory. Import a shared lemma from the smallest module that provides it. For example, the [general fixed-deletion theorem](../SquarePacking/HypercubePacking.lean#L180) applies in every dimension from two onwards, including dimension three.

1. Connect the new module to [SquarePacking.lean](../SquarePacking.lean) through its topic. Run `lean --run verification/Imports.lean` to check the source graph.
2. Build the affected topic. For a new public claim, record the exact hypotheses in [Signatures.lean](../verification/Signatures.lean) and check the dependencies in [Axioms.lean](../verification/Axioms.lean).
3. Update the subject page, including declaration links. If the proof uses external computation, document the mathematical input, how the program tests it and how to reproduce the check.
