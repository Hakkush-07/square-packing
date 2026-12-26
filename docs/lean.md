# Navigating the Lean library

[Results](../README.md) · [Notation](notation.md) · [Subject index](#where-the-theorems-live) · [Build and verify](verification.md) · [All imports](../SquarePacking.lean) · [Adding a proof](#adding-or-moving-a-proof)

Choose a subject below to try a theorem or find its proof. The [subject pages](../README.md#results) explain the mathematics. Here, `#check` prints a theorem’s statement, including its hypotheses, and `example` shows how to use it in a proof.

Each Lean block stands alone. After [setting up Lean](verification.md#lean-proofs), save the [wasted space example](#wasted-space) as `Example.lean` and run these commands from the repository root.

```sh
lake build SquarePacking.WastedSpace
lake env lean Example.lean
```

For another example, build the module on its first `import` line. The `open` line lets you use shorter names. For example, `import SquarePacking.AddingSquares` loads the grid results and `open SquarePacking.WastedSpace` lets you write `minimumSide_extra_lower`.

## Where the theorems live

| Subject | Example import after `SquarePacking.` | Mathematics |
| --- | --- | --- |
| [Wasted space](#wasted-space) | [`WastedSpace`](../SquarePacking/WastedSpace.lean) | [Sharp order at half-integers](wasted-space.md) |
| [Grid deficiency](#grid-deficiency) | [`Deficiency.Asymptotics`](../SquarePacking/Deficiency/Asymptotics.lean) | [Growth order](grid-deficiency.md#the-cost-of-shrinking-a-perfectly-tiled-square) and [limit points](grid-deficiency.md#limit-points) |
| [Adding squares to a grid](#adding-squares-to-a-grid) | [`AddingSquares`](../SquarePacking/AddingSquares.lean) | [Side increase for extra tiles](adding-squares.md) |
| [Orientations and tilt](#orientations-and-tilt) | [`Orientations`](../SquarePacking/Orientations.lean) | [Optimal angles and tilt counts](orientations.md) |
| [Finite square packings](#finite-square-packings) | [`Finite.EightDeletions`](../SquarePacking/Finite/EightDeletions.lean) | [Exact values and bounds by count](finite-square-packing.md) |
| [Göbel packings](#göbel-packings) | [`Finite.Goebel.Cutoffs`](../SquarePacking/Finite/Goebel/Cutoffs.lean) | [Improving staircases and strips](goebel-packings.md) |
| [Rectangle packing](#rectangle-packing) | [`Finite.Narrow`](../SquarePacking/Finite/Narrow.lean) | [Height at a given width](square-packing.md#narrow-rectangles) |
| [Cube packing](#cube-packing) | [`CubePacking.SixFace`](../SquarePacking/CubePacking/SixFace.lean) | [Finite counts](finite-cube-packing.md) and [wasted volume](cubic-asymptotics.md) |
| [Hypercube packing](#hypercube-packing) | [`HypercubePacking.OneDeletion`](../SquarePacking/HypercubePacking/OneDeletion.lean) | [Deleting one tile](hypercube-packing.md) |
| [Unavoidable sets and piercing](#unavoidable-sets-and-piercing) | [`Piercing`](../SquarePacking/Piercing.lean) | [Finite boxes](unavoidable-sets.md) and [planar density](piercing-density.md) |
| [Related problems](#related-problems) | [`Deficiency.Steps.Envelope`](../SquarePacking/Deficiency/Steps/Envelope.lean) | [Extending a compressed packing](related-problems.md#twelve-steps-and-the-envelope) |

## Wasted space

The first theorem gives both bounds in $W(k+1/2)=\Theta(k^{3/5})$. The second gives a uniform lower bound for rectangles and squares with positive real side lengths.

```lean
import SquarePacking.WastedSpace
open SquarePacking.WastedSpace

#check halfInteger_three_fifths_theta
#check uniformWaste_three_fifths
```

<details>
<summary>Proofs of the asymptotic and finite waste bounds</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| [How much area is wasted?](wasted-space.md) | [WastedSpace](../SquarePacking/WastedSpace.lean) | [Geometry](../SquarePacking/Geometry/), [Transport](../SquarePacking/Transport/) and [Fourier](../SquarePacking/Fourier/) are shared with the deletion argument. See [how the proof gives the exponent](wasted-space.md#why-the-exponent-is-three-fifths). |
| What do six slicing directions control? | [Slicing](../SquarePacking/WastedSpace/Slicing.lean) | [Angular energy](../SquarePacking/WastedSpace/Slicing/Energy.lean) from [local inputs](../SquarePacking/WastedSpace/Slicing/Sites.lean) and a [periodic detector](../SquarePacking/WastedSpace/Slicing/Detector.lean) |
| What is the sharp half-integer minimum? | [Half-integers](../SquarePacking/Finite/HalfIntegers.lean) | [Measure bound](../SquarePacking/Finite/Measure.lean), [periodic regions](../SquarePacking/Finite/Periodic.lean), [rectangles](../SquarePacking/Finite/Rectangles.lean) and [enlargement](../SquarePacking/Finite/Envelope.lean) |
| When does beating the grid cost more than five? | [Grid](../SquarePacking/Finite/Grid.lean) | [Local certificates and cited bounds](../SquarePacking/Finite/Endpoints.lean) |

The [sharp finite minimum](wasted-space.md#how-little-can-half-a-unit-cost) uses six board certificates and a periodic density bound. [Patches](../SquarePacking/Finite/Patches.lean) derives both from the array and placement checks and planar Brunn–Minkowski. The rectangle and enlargement arguments use the [same measure](../SquarePacking/Finite/Patches/Measure.lean) as the wall estimate.

The grid theorems take `GridCertificates` for twelve local boards and `CitedBounds` for 32 survey inequalities. Callers with the full fifteen-board `Certificates` can pass it directly. Lean applies `Certificates.grid` to select the twelve boards. [Grid certificates](../SquarePacking/Finite/Endpoints.lean#L50) · [Verification guide](verification.md#finite-squares-and-half-integer-rectangles)

</details>

## Grid deficiency

`packingDeficiency k` is the minimum number $D(k)$ of deletions that allow a smaller square. For $k\ge1$, `cStar k` is the last count that still forces side $k$, so $c^\ast(k)=D(k)-1$. The two theorems give the [sharp order of the threshold](../SquarePacking/Deficiency/Asymptotics.lean#L33) and the [limit points of $D(k)/k^{3/8}$](../SquarePacking/Deficiency/Asymptotics.lean#L58).

```lean
import SquarePacking.Deficiency.Asymptotics
open SquarePacking

#check Deficiency.cStar_three_eighths_theta
#check Deficiency.Coefficients.normalized_deficiency_limit_points

example {k : ℕ} (hk : 1 ≤ k) :
    packingDeficiency (2 * k) ≤ 2 * packingDeficiency k + 1 := by
  simpa only [two_mul] using Deficiency.Coefficients.join hk hk
```

The example joins two copies of a compressed grid. For the join alone, import [`Deficiency.Coefficients.Join`](../SquarePacking/Deficiency/Coefficients/Join.lean). The [general interval theorem](../SquarePacking/Deficiency/Coefficients/Limits.lean#L45) takes an eventual upper bound. In `Deficiency.Asymptotics` the [four-orientation construction](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33) supplies [that bound](../SquarePacking/Deficiency/Asymptotics.lean#L51) and matches the [lower bound](../SquarePacking/Deficiency.lean#L23).

<details>
<summary>Compression, coefficient estimates and explicit bounds</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| [When can a square grid shrink?](grid-deficiency.md) | [Lower bound and left limit](../SquarePacking/Deficiency.lean) · [Matching bounds for packings](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78) | [Compression](../SquarePacking/Deficiency/Compression.lean) · [Chord counting](../SquarePacking/Deficiency/ChordCounting.lean) · [Four-orientation construction](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33) |
| What can we prove about normalized deficiency? | [Deficiency.Coefficients](../SquarePacking/Deficiency/Coefficients.lean) and [limit points](../SquarePacking/Deficiency/Coefficients/Limits.lean) | [Path certificate](../SquarePacking/Deficiency/Coefficients/Paths.lean), [four-wall optimization](../SquarePacking/Deficiency/Coefficients/Budget.lean), [split contacts](../SquarePacking/Deficiency/Coefficients/Charging.lean), [middle angles](../SquarePacking/Deficiency/Coefficients/Middle.lean), [signed blocks](../SquarePacking/Deficiency/Coefficients/Blocks.lean) and [remaining assumptions](verification.md#deficiency-coefficients) |
| What explicit lower bound holds for all grids? | [Effective deficiency](../SquarePacking/Deficiency/Effective/Bound.lean) | [Radius comparison](../SquarePacking/Deficiency/Effective/Projection.lean), [finite rates](../SquarePacking/Deficiency/Effective/Levels.lean), [Fourier scale](../SquarePacking/Deficiency/Effective/Tail.lean) and [remaining assumptions](verification.md#effective-deficiency) |
| How fast can the deletion threshold increase? | [Envelope and interval bounds](../SquarePacking/Deficiency/Steps/Envelope.lean) | [Corner](../SquarePacking/Deficiency/Steps/Corner.lean), [border](../SquarePacking/Deficiency/Steps/Join.lean), [overlap](../SquarePacking/Deficiency/Steps/Overlap.lean) and [external inputs](../verification/external/steps/README.md) |

</details>

## Adding squares to a grid

For $1\le m\le k$, the first two theorems bound $s(k^2+m)-k$ above and below by constant multiples of $k^{-2/5}+m/k$. The third gives the exact tile count and waste on an interval before the first extra tile fits.

```lean
import SquarePacking.AddingSquares
open SquarePacking.WastedSpace

#check minimumSide_extra_lower
#check minimumSide_extra_upper
#check grid_plateau_two_fifths
```

<details>
<summary>Proof of the grid threshold and constructions above it</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| [How much must an integer square grow to hold one more tile?](adding-squares.md#the-first-extra-square) | [GridThreshold](../SquarePacking/WastedSpace/GridThreshold.lean) | [Daniel’s lower bound](../vendor/evand/above-int/AboveInt/SqrtAboveInteger.lean), [two analytic estimates](../SquarePacking/WastedSpace/GridThreshold/Tests.lean), [explicit margin](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L60), [summed bound](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L116), [Fourier estimate](../SquarePacking/WastedSpace/GridThreshold/CutoffFourier.lean), [waste obstruction](../SquarePacking/WastedSpace/GridThreshold/Obstruction.lean), [side bounds](../SquarePacking/WastedSpace/GridThreshold/SideBounds.lean) and [grid plateau](../SquarePacking/WastedSpace/GridThreshold.lean#L62). |
| [What remains after subtracting the area bound above a grid?](adding-squares.md#the-uniform-additive-gap) | [Uniform gap](../SquarePacking/Finite/UniformGap.lean#L156) | [Waste just above an integer](../SquarePacking/WastedSpace/AboveGridWaste.lean#L89) and the [first extra tile](../SquarePacking/WastedSpace/OrientationThreshold.lean) |
| [Can the same tilt work for every large grid?](adding-squares.md#one-tilt-for-all-large-grids) | [Explicit angle and starting grid](../SquarePacking/Finite/Goebel/FixedTilt.lean#L55) | [Shared parameters](../SquarePacking/Finite/Goebel/Variable.lean#L70) and [sharp orders for the starting grid](../SquarePacking/Finite/GridCutoffs.lean#L88) |
| [How many extra squares fit below $k+3/5$?](adding-squares.md#explicit-constructions) | [Fixed slopes](../SquarePacking/Finite/TiltedRows/Repeat.lean#L89) and [two-orientation waste](../SquarePacking/Finite/TiltedRows/Envelope.lean#L146) | [Strip](../SquarePacking/Finite/TiltedRows/Strip.lean#L146), [join](../SquarePacking/Finite/TiltedRows/Join.lean#L43), [averaging](../SquarePacking/Finite/TiltedRows/Average.lean#L79) and [external inputs](../verification/external/tilted-rows/) |

</details>

## Orientations and tilt

For sufficiently large $n$, `exact_optimum` says that two orientations suffice for an optimum exactly when $s(n)$ is an integer. The example shows how to keep the same orientation bound after discarding the last tile.

```lean
import SquarePacking.Orientations
open SquarePacking

#check WastedSpace.NonintegerOptima.exact_optimum

example {a b : ℝ} {n j : ℕ} {P : Packing (Fin (n + 1)) a b} (h : P.UsesAtMost j) :
    (P.firstTiles (Nat.le_succ n)).UsesAtMost j :=
  h.firstTiles (Nat.le_succ n)
```

<details>
<summary>How many orientations are necessary?</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| [How many orientations suffice?](orientations.md#the-cost-of-limiting-orientations) | [Orientations](../SquarePacking/WastedSpace/Orientations.lean) | [Staircase construction](../SquarePacking/WastedSpace/Staircase.lean), [fixed-angle waste](../SquarePacking/WastedSpace/FixedOrientations.lean), [improvement over a fixed list](../SquarePacking/WastedSpace/FixedOrientations/Improvement.lean), [chord bounds](../SquarePacking/WastedSpace/Chords.lean) and the [two-orientation lower bound](../SquarePacking/WastedSpace/TwoOrientationLower.lean). |
| [What happens near an integer?](orientations.md#two-orientations-near-integers) | [TwoOrientationAbove](../SquarePacking/WastedSpace/TwoOrientationAbove.lean) and [TwoOrientationBelow](../SquarePacking/WastedSpace/TwoOrientationBelow.lean) | Sharp waste laws with two orientations, strict compression and prescribed deletions. See [bounded inclinations](../SquarePacking/WastedSpace/BoundedTilt/Energy.lean), [middle-height estimates](../SquarePacking/WastedSpace/TwoOrientationBelow/Height.lean), and [constructions](../SquarePacking/WastedSpace/TwoOrientations.lean). |
| [When can two orientations be optimal?](orientations.md#noninteger-optima) | [NonintegerOptima](../SquarePacking/WastedSpace/NonintegerOptima.lean) | [Uniform construction](../SquarePacking/WastedSpace/NonintegerOptima/Upper.lean), [exact criterion](../SquarePacking/WastedSpace/NonintegerOptima/Optimal.lean), [side savings](../SquarePacking/WastedSpace/NonintegerOptima/Savings.lean) and [exceptions to every pair of inclinations](../SquarePacking/WastedSpace/NonintegerOptima/Exceptions.lean). |
| [How many orientations does strict compression need?](orientations.md#strict-compression) | [CompressionAngles](../SquarePacking/WastedSpace/CompressionAngles.lean) | Deletion orders for [three](../SquarePacking/WastedSpace/CompressionAngles/Three.lean) and [four](../SquarePacking/WastedSpace/CompressionAngles/Four.lean) orientations, the [four required populations](../SquarePacking/WastedSpace/CompressionAngles/Populations.lean), [matching list bounds](../SquarePacking/WastedSpace/CompressionAngles/Lists.lean) and the [interval of exact side lengths](../SquarePacking/WastedSpace/CompressionAngles/Interval.lean). |
| [When does an extra tile fit with a fixed number of orientations?](orientations.md#adding-tiles-to-a-grid) | [OrientationThreshold](../SquarePacking/WastedSpace/OrientationThreshold.lean) | Matching bounds for every orientation budget and exact grid intervals for one and two angles. See [two small orientations](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean), [necessary maximum tilt](../SquarePacking/WastedSpace/OrientationThreshold/Cap.lean) and the [discrete pairing argument](../SquarePacking/WastedSpace/OrientationThreshold/Pairing.lean#L120). |

</details>

<details>
<summary>How many tiles must tilt, and by how much?</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| [How many tiles must turn?](orientations.md#how-many-tiles-must-turn) | [TiltCounts](../SquarePacking/WastedSpace/TiltCounts.lean) | [TiltScales](../SquarePacking/WastedSpace/TiltScales.lean) gives the counts with [two](../SquarePacking/WastedSpace/TiltScales.lean#L189) and [three orientations](../SquarePacking/WastedSpace/TiltScales/ThreeOrientations.lean#L76), [simultaneous populations](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L183), [both counts down to one extra tile](../SquarePacking/WastedSpace/TiltScales/Near.lean#L114) and [the fourth inclination](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L128). |
| [Which counts can occur?](orientations.md#counts-with-two-or-three-orientations) | [Matching](../SquarePacking/WastedSpace/TiltScales/Matching.lean) and [TailSharpness](../SquarePacking/WastedSpace/TiltScales/TailSharpness.lean) | [Prescribing populations](orientations.md#constructing-the-populations) with three orientations, including exactly one extra tile, and attaining the upper tail with four or five orientations. |
| [How many sharp tail counts can one packing attain?](orientations.md#sharp-counts-at-several-thresholds) | [SimultaneousTails](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean) | [Forced inclinations](../SquarePacking/WastedSpace/TiltScales/Tails/Separate.lean), [signed angle reuse](../SquarePacking/WastedSpace/TiltScales/Tails/Angles.lean) and the [unique maximizing sequence](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L95). |
| [Which limiting counts can occur together?](orientations.md#prescribing-the-limiting-counts) | [TailProfiles](../SquarePacking/WastedSpace/TailProfiles.lean) | The [square-root criterion](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L56), [separated tails](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L37), [exact limits](../SquarePacking/WastedSpace/TailProfiles/Realize.lean) and [countable supports](../SquarePacking/WastedSpace/TailProfiles/Supports.lean). |

</details>

<details>
<summary>Checking two examples from the tilt threshold table</summary>

The [orientation counts for two pairs of thresholds](orientations.md#sharp-counts-at-several-thresholds) follow from the [formula for a finite set of exponents](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L46). In the first pair, halving $1/3$ gives the second exponent. In the second pair the two halves require separate angles.

```lean
import SquarePacking.WastedSpace.TiltScales.SimultaneousTails
import Mathlib.Tactic.NormNum
open SquarePacking.WastedSpace.Tails

example : budget {1 / 3, 1 / 6} = 6 := by
  norm_num [formula, Finset.image_insert, Finset.insert_union, Finset.card_insert_of_notMem]

example : budget {1 / 3, 1 / 4} = 7 := by
  norm_num [formula, Finset.image_insert, Finset.insert_union, Finset.card_insert_of_notMem]
```

</details>

<a name="checking-the-finite-square-results"></a>

## Finite square packings

The [finite square packing catalogue](finite-square-packing.md#results-by-count) links each tile count to the argument and its inputs. The [eight-deletion table](finite-square-packing.md#eight-deletions-from-a-square-grid) pairs each certificate with the Lean theorem for the whole interval.

Compare $s(433)=21$ with the full result $s(k^2-8)=k$ for $k\ge16$. The first theorem needs the mass and coverage of the same table. The second combines checks at sides 17–21 with [cited results](verification.md#eight-deletions) at 16 and from 22 onward.

```lean
import SquarePacking.Finite.EightDeletions
#check SquarePacking.Finite.minimumSide_433
#check SquarePacking.Finite.minimumSide_eight_deletions
```

<details>
<summary>Proof files for deletions and strip measures</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| Can six deletions suffice? | [SixDeletions](../SquarePacking/Finite/SixDeletions.lean) | [Closed-tile counting](../SquarePacking/Finite/StrictCover.lean), [uniform rectangle proof](../SquarePacking/Finite/SixDeletions/) and [seven cubic deletions](../SquarePacking/CubePacking/SevenDeletions.lean) |
| What happens after seven deletions at sides 7–14? | [SevenDeletions](../SquarePacking/Finite/SevenDeletions.lean) | [One-sided limits](../SquarePacking/Finite/SevenDeletions/Boundary.lean), [selector contacts](../SquarePacking/Finite/SevenDeletions/Contact.lean), [charges](../SquarePacking/Finite/SevenDeletions/Charge.lean), [rotation after enlargement](../SquarePacking/Finite/SevenDeletions/Tilt.lean) and [neighbor compensation](../SquarePacking/Finite/SevenDeletions/Compensation.lean) |
| Can eight deletions save space for $k\ge16$? | [EightDeletions](../SquarePacking/Finite/EightDeletions.lean#L170) | [Selectors and points at 17–18](../SquarePacking/Finite/EightDeletions/Selectors.lean#L107), [integrated counting](../SquarePacking/Finite/EightDeletions/Selectors.lean#L161), [cell and segment charges at 19–21](../SquarePacking/Finite/EightDeletions.lean#L63), [disjoint counting](../SquarePacking/Finite/EightDeletions.lean#L99), [external inputs](verification.md#eight-deletions). |
| What does the strip measure imply? | [StripMeasure](../SquarePacking/StripMeasure.lean) | [Rectangle estimate](../SquarePacking/StripMeasure/Rectangle.lean) and a separate [counterexample to the original score](../SquarePacking/StripMeasure/Contact.lean). |

Run `lake build SquarePacking.Finite` to build the [finite results](../SquarePacking/Finite.lean) together. For a single family, use the corresponding module above, such as `SquarePacking.Finite.SixDeletions`.

</details>

<details>
<summary>Six deletions and the transfer to cubes</summary>

| Result | Lean declaration | Inputs |
| --- | --- | --- |
| $s(43)\ge6.944$ | [Finite.minimumSide_43_lower](../SquarePacking/Finite/SixDeletions/Shortened.lean#L86) | `Shortened.seven.Checked` |
| $s(58)\ge7.9804$ | [Finite.minimumSide_58_lower](../SquarePacking/Finite/SixDeletions/Shortened.lean#L91) | `Shortened.eight.Checked` |
| $s(75)=9$ | `Finite.minimumSide_75` | `nine.Certified` or `nineCross.Certified` |
| $s_3(722)=9$ | `CubePacking.minimumSide_722` | Either side-nine check and the half-strip cover |
| $s(k^2-6)=k$ for $k\ge9$ | `Finite.minimumSide_six_deletions` | `Uniform` and `FiniteChecks` |
| $s_3(n)=k$ for $k^3-7\le n\le k^3$, $k\ge9$ | `CubePacking.minimumSide_seven_deletions_interval` | The square family and the half-strip cover |
| The same cube interval for $k\ge5$ | `CubePacking.minimumSide_seven_deletions_interval_of_five` | The preceding inputs and `GridPlanes.CoversFiveToEight` |

For six deletions, [`Replay.uniform`](../SquarePacking/Finite/SixDeletions/Interpolation.lean) takes the [array checks](../SquarePacking/Finite/SixDeletions/LayoutCheck.lean) and `Replay.Local`, the arithmetic bounds on the two [reduced placement domains](../SquarePacking/Finite/SixDeletions/Reduction.lean). [`Replay.Nine.certified`](../SquarePacking/Finite/SixDeletions/Nine.lean) builds a strict cover using the second side-nine threshold. Adding the [four earlier certificates](../SquarePacking/Finite/SixDeletions/Rows.lean) gives `FiniteChecks`. The [cubic deductions](../SquarePacking/CubePacking/SevenDeletions.lean) keep the half-strip transfer separate from the weighted-plane bounds. The [verification guide](verification.md#six-deletions) identifies the external real-arithmetic checks and subdivisions.

</details>

<details>
<summary>Seven deletions and the endpoint for 93 tiles</summary>

The [seven-deletion module](../SquarePacking/Finite/SevenDeletions.lean) has one theorem per board. The names use the tile count. For $93$ squares, `Finite.minimumSide_93` takes `ten.Endpoint` and gives $9.975<s(93)$. The proof combines [separating projections](../SquarePacking/Finite/SevenDeletions/Projection.lean), [inward perturbations](../SquarePacking/Finite/SevenDeletions/Perturbation.lean) and [the limit on shared charge](../SquarePacking/Finite/SevenDeletions/Contact.lean).

[Lines](../SquarePacking/Finite/SevenDeletions/Lines.lean) constructs fields from weighted intervals. Its `oneSided`, `endpoint` and `covered` theorems take the local interval bounds. [Table.assemble](../SquarePacking/Finite/SevenDeletions/Requests.lean) constructs the compensation from local alternatives and a finite graph for `Finite.minimumSide_114`. `Finite.minimumSide_seven_deletions` combines the four exact results for $11\le k\le14$. Its `ExactChecks` consists of `NeighborChecks` at side eleven and the three single-tile covers at sides twelve through fourteen. [`Finite.minimumSide_seven_deletions_of_eleven`](../SquarePacking/Finite/SevenDeletions.lean#L77) takes two cited ranges to extend the result to all $k\ge11$. [External inputs and budgets](verification.md#seven-deletions)

</details>

## Göbel packings

For a staircase, a standard strip or a longer strip, including upright extensions, the first conclusion of `Family.cutoffs` gives a strictly smaller packing above 688 tiles. `CutoffChecks` supplies the [finite comparisons](verification.md#smaller-göbel-packings) below integer part 100.

```lean
import SquarePacking.Finite.Goebel.Cutoffs
open SquarePacking

example {L : ℝ} {n : ℕ} (family : Goebel.Family L n)
    (checks : Goebel.CutoffChecks) (more : 688 < n) : minimumSide n < L :=
  (family.cutoffs checks).1 more
```

<details>
<summary>Local rigidity, smaller packings and general side bounds</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| Which tiles prevent local compression? | [Göbel packings](../SquarePacking/Finite/Goebel.lean) | [Diagonal chords](../SquarePacking/Finite/Goebel/Segment.lean), [staircase rows](../SquarePacking/Finite/Goebel/Elbow.lean), [rigidity](../SquarePacking/Finite/Goebel/Rigidity.lean) and [motions](../SquarePacking/Finite/Goebel/Motion.lean) |
| When do Göbel packings admit smaller replacements? | [Common cutoffs](../SquarePacking/Finite/Goebel/Cutoffs.lean) and [standard strips](../SquarePacking/Finite/Goebel/Strips.lean) given finite packing inputs | [Four blocks for 1,309](../SquarePacking/Finite/Goebel/Composition.lean), [two-band assembly](../SquarePacking/Finite/Goebel/Assembly.lean) and [strict improvement from side 100](../SquarePacking/Finite/Goebel/Comparison.lean). The [family formulas](../SquarePacking/Finite/Goebel/Families.lean) give the [half-unit saving](../SquarePacking/Finite/Goebel/Savings.lean). The [upright–diamond estimates](../SquarePacking/Finite/Diamonds.lean) assume the geometric bounds. |
| How much can the outer layer of a Göbel square hold? | [Ring bounds](../SquarePacking/Finite/Goebel/Ring.lean) given the mark cover and area estimates | [Smaller packing](../SquarePacking/Finite/Goebel/Ring/Construction.lean), [finite rows of marks](../SquarePacking/Finite/Goebel/Ring/Slice.lean), [local estimates](../SquarePacking/Finite/Goebel/Ring/Local.lean) and [one exception per corner](../SquarePacking/Finite/Goebel/Ring/Marks.lean). [Scope of the proof](verification.md#changing-the-outer-layer) |
| How much side length suffices for any positive tile count? | [Explicit bounds for two and three orientations](../SquarePacking/Finite/Goebel/Upper.lean) | [Fixed and variable stack heights](../SquarePacking/Finite/Goebel/Variable.lean), the [three-orientation waste bound](../SquarePacking/WastedSpace/Orientations.lean#L135) and [sharpness at one extra tile](../SquarePacking/Finite/Goebel/Sharp.lean) |

The local Göbel proof uses only the geometric hypotheses on the selected tiles.

</details>

## Rectangle packing

Two tiles in a rectangle of width $1\le W<2$ need height at least two. Here `.mp` selects the necessary condition from `two_iff`, and `⟨P⟩` supplies the packing. `LocalBounds` collects the [three one-tile inequalities](../verification/external/narrow/README.md).

```lean
import SquarePacking.Finite.Narrow
open SquarePacking

example (h : Narrow.LocalBounds) {W H : ℝ} (lo : 1 ≤ W) (hi : W < 2)
    (P : Packing (Fin 2) W H) : 2 ≤ H :=
  (Narrow.two_iff h lo hi).mp ⟨P⟩
```

The [narrow rectangle theorem](../SquarePacking/Finite/Narrow.lean) combines [separating slopes](../SquarePacking/Finite/Narrow/Walk.lean), [total variation](../SquarePacking/Finite/Narrow/Variation.lean) and [parity](../SquarePacking/Finite/Narrow/Parity.lean). See also the [unique minimizing slope](../SquarePacking/Finite/Narrow/Minimum.lean) and the [matching packings](../SquarePacking/Finite/Narrow/Construction.lean).

## Cube packing

The half-strip check transfers six, seven, eight and nine planar deletions to seven, nine, ten and eleven cubic deletions, respectively. Opening `SquarePacking.CubePacking` makes `minimumSide` refer to cubes. Each planar hypothesis keeps its full name.

```lean
import SquarePacking.CubePacking.SixFace
open SquarePacking.CubePacking

example (h : SixFace.Replay .halfStrip) (planar : SquarePacking.minimumSide 75 = 9) :
    minimumSide 722 = 9 :=
  minimumSide_cube_sub_succ_of_planar (k := 9) (j := 6) h
    (by decide) (by decide) (by decide) planar

example (h : SixFace.Replay .halfStrip) (planar : SquarePacking.minimumSide 114 = 11) :
    minimumSide 1322 = 11 :=
  minimumSide_interval_of_le_cStar (k := 11) (by decide)
    (nine_le_cStar_of_planar_seven h (by decide) planar) (by decide) (by decide)

example (h : SixFace.Replay .halfStrip) (planar : SquarePacking.minimumSide 248 = 16) :
    minimumSide 4086 = 16 :=
  minimumSide_cube_sub_ten_of_planar (k := 16) h (by decide) planar

example (h : SixFace.Replay .halfStrip) (planar : SquarePacking.minimumSide 1015 = 32) :
    minimumSide 32757 = 32 :=
  minimumSide_interval_of_le_cStar (k := 32) (by decide)
    (eleven_le_cStar_of_planar_nine h (by decide) planar) (by decide) (by decide)
```

<details>
<summary>Proof files for finite counts, transfers and asymptotics</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| Which cube counts force a given side? | [CubePacking.Finite](../SquarePacking/CubePacking/Finite.lean) | [Common geometry](../SquarePacking/CubePacking/Geometry/), [side-three estimates](../SquarePacking/CubePacking/SideThree/), [weighted planes](../SquarePacking/CubePacking/GridCover.lean) and [square-containing sections](../SquarePacking/CubePacking/SquareSections.lean). Each side-three count has its own [build target](verification.md#checking-a-side-three-result-on-its-own). |
| How do planar bounds transfer to cubes? | [CubePacking](../SquarePacking/CubePacking.lean) | [Two opposite faces and six faces](#following-the-two-cube-transfers) give independent bounds. |
| [When do nine to eleven deletions still force side $k$?](cubic-asymptotics.md#nine-ten-and-eleven-deletions-from-a-cubic-grid) | [NineDeletions](../SquarePacking/CubePacking/NineDeletions.lean#L26) · [TenDeletions](../SquarePacking/CubePacking/TenDeletions.lean#L39) · [ElevenDeletions](../SquarePacking/CubePacking/ElevenDeletions.lean#L23) | The [half-strip bound](../SquarePacking/CubePacking/SixFace.lean#L98) and the [whole-interval deduction](../SquarePacking/CubePacking/SixFace.lean#L106) apply to each of the [three planar ranges](grid-deficiency.md#guarantees-for-larger-grids). |
| How many cubes force side three? | [Finite cube packings](../SquarePacking/CubePacking/Finite.lean) | The [16-cube proof](../SquarePacking/CubePacking/Sixteen.lean) uses shared side-three checks and [three groups of local inputs](../verification/external/sixteen/README.md#what-lean-proves). Each of the [earlier results](verification.md#checking-a-side-three-result-on-its-own) also has a separate import. |
| [How many deletions suffice to shrink a cubic grid?](cubic-asymptotics.md#the-shell-construction-and-strict-compression) | [DeletionUpper](../SquarePacking/CubePacking/Asymptotics/DeletionUpper.lean#L20) | [ShellBounds](../SquarePacking/CubePacking/Asymptotics/ShellBounds.lean) sums the [shell recurrence](../SquarePacking/CubePacking/Asymptotics/Shell.lean#L194). The [planar theorem](../SquarePacking/Deficiency/Asymptotics.lean#L33) gives exponent $11/8$ for cubes, and the [staircase proof](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L73) independently gives $7/5$. |
| What happens at large cubic side lengths? | [CubePacking.Asymptotics](../SquarePacking/CubePacking/Asymptotics.lean) | [Direct construction](../SquarePacking/CubePacking/CubicWaste.lean), [shells](../SquarePacking/CubePacking/Asymptotics/Shell.lean) and [analytic estimates](cubic-asymptotics.md#lean-verification-of-the-cubic-asymptotics). |

</details>

### Following the two cube transfers

Both arguments use the [geometry of plane sections](../SquarePacking/CubePacking/Sections/). They count different layers of a packing.

- **Two opposite faces.** [Dichotomy](../SquarePacking/CubePacking/Dichotomy.lean) gives a geometric alternative for one tile at a wall. [Transfer](../SquarePacking/CubePacking/Transfer.lean) turns it into a deletion bound. [WastedVolume](../SquarePacking/CubePacking/WastedVolume.lean) uses the same alternative at real side lengths.
- **Six faces.** [SixFace](../SquarePacking/CubePacking/SixFace.lean) combines the wall inequalities and [corner count](../SquarePacking/CubePacking/SixFace/Counting.lean). A [planar obstruction with $j\ge2$ deletions](../SquarePacking/CubePacking/SixFace.lean#L76) yields at least $j+1$ cubic deletions. The integer bound gives $j+2$ for [seven](../SquarePacking/CubePacking/SixFace.lean#L113), [eight](../SquarePacking/CubePacking/SixFace.lean#L119) and [nine](../SquarePacking/CubePacking/SixFace.lean#L125) planar deletions.

These commands build the six-face proof and check both orientation covers.

```sh
lake build SquarePacking.CubePacking.SixFace
lake exe checkSixFace
```

The six-face [certificate checker](../SquarePacking/CubePacking/SixFace/Certificate.lean) uses [rational arithmetic](../SquarePacking/CubePacking/SixFace/Arithmetic.lean) to check a subdivision of the orientation domain. [Soundness](../SquarePacking/CubePacking/SixFace/Soundness.lean) proves why the tests cover the geometric alternatives. The [compiled checker](../verification/external/six-face/README.md) evaluates the tests on the supplied trees. The [two-face program](../verification/external/two-face/README.md) subdivides its own boxes. Both checker results appear as explicit hypotheses. The [verification guide](verification.md#external-computation) also explains the side-three cover classes, which have no global instances.

### Side three

Given the [local checks](../verification/external/sixteen/README.md#what-lean-proves), [`minimumSide_sixteen_of_checks`](../SquarePacking/CubePacking/Sixteen.lean#L41) proves $s_3(16)=3$. The same module gives the interval through 27 and the eleven-deletion bound.

Two shorter proofs illustrate different counting arguments. The [19-cube proof](../SquarePacking/CubePacking/Nineteen.lean) uses a weighted count with an external orientation cover. The [22-cube proof](../SquarePacking/CubePacking/TwentyTwo.lean) uses [21 marks](../SquarePacking/CubePacking/TwentyTwo/Cover.lean) and proves the cover in Lean.

<details>
<summary>Geometric checks for 16 cubes and the earlier 17-cube argument</summary>

**Sixteen cubes.** [Position](../SquarePacking/CubePacking/Sixteen/Position.lean), [Seven](../SquarePacking/CubePacking/Sixteen/Seven.lean), [Six](../SquarePacking/CubePacking/Sixteen/Six.lean) and [Available](../SquarePacking/CubePacking/Sixteen/Available.lean) treat the translation and mark budgets. [Roles](../SquarePacking/CubePacking/Sixteen/Roles.lean) and [Balance](../SquarePacking/CubePacking/Sixteen/Balance.lean) connect the physical assignments to the charge counts. [Ownership](../SquarePacking/CubePacking/Sixteen/Ownership.lean) builds the owner maps. [Board](../SquarePacking/CubePacking/Sixteen/Board.lean) derives the common-face inputs and [Checks](../SquarePacking/CubePacking/Sixteen/Checks.lean) handles the geometric obstructions in both views. The [external replays](../verification/external/sixteen/README.md#reproducing-the-checks) supply the numerical and finite parts.

[Seventeen](../SquarePacking/CubePacking/Seventeen.lean) exposes `minimumSide_seventeen_of_checks`. [Paths](../SquarePacking/CubePacking/Seventeen/Paths.lean) handles the two orientation ranges and the shorter cross-edge hull. [Vertices](../SquarePacking/CubePacking/Seventeen/Vertices.lean) converts the corner tests into full rectangles and fifths.

</details>

### Twenty squares from 114 cubes

[LocalChecks.oneCube](../SquarePacking/CubePacking/SquareSections/LocalChecks.lean) combines [clipped section lengths](../SquarePacking/CubePacking/SquareSections/Band.lean), [supports](../SquarePacking/CubePacking/SquareSections/Supports.lean) and the [eight-corner estimate](../SquarePacking/CubePacking/SquareSections/IntegratedArea.lean). The [common-plane theorem](../SquarePacking/CubePacking/SquareSections.lean) uses this input without a planar assumption. The corollaries take the planar equalities as explicit hypotheses. The [20-square result](https://squaremath.org/cases/20.html) gives exact side five from 114 cubes and the [21-square result](https://squaremath.org/cases/21.html) suffices from 115. [Verification commands](verification.md#square-containing-sections)

## Hypercube packing

The arguments of `minimumSide` are the dimension and the number of tiles. In dimension four, removing one of the $3^4=81$ unit hypercubes still leaves 80 that require side three.

```lean
import SquarePacking.HypercubePacking.OneDeletion
open SquarePacking.HypercubePacking

example : minimumSide 4 80 = 3 :=
  minimumSide_pow_sub_one (d := 4) (k := 3) (by decide) (by decide)
```

[HypercubePacking](../SquarePacking/HypercubePacking.lean) collects [one deletion](../SquarePacking/HypercubePacking/OneDeletion.lean), the [common ball](../SquarePacking/HypercubePacking/CommonBall.lean), the [dimension-seven argument](../SquarePacking/HypercubePacking/Seven.lean) and [growth with dimension](../SquarePacking/HypercubePacking/DimensionLimit.lean).

## Unavoidable sets and piercing

The first theorem gives an interval of cube sides where exactly eleven points are needed if boundary hits count. The second gives the sharp density $2/\sqrt{3}$ in the plane.

```lean
import SquarePacking.Piercing
open SquarePacking.Piercing

#check closedNumber_three_eq_eleven
#check Planar.density_eq
```

<details>
<summary>Finite marks, fractional bounds and planar density</summary>

For finite boxes, start with [finite weights](../SquarePacking/Piercing/Finite.lean) and [fractional bounds at side three](../SquarePacking/Piercing/SideThree.lean). For the plane, follow [limiting density](../SquarePacking/Piercing/Density.lean), the [sharp planar theorem](../SquarePacking/Piercing/Planar.lean) and [density in disks](../SquarePacking/Piercing/Planar/Disk/Annuli.lean).

[Twenty marks](../SquarePacking/Piercing/SideThree/Twenty.lean) gives both `closedNumber_of_checks` and `axial_minimum`. [Profiles](../SquarePacking/Piercing/SideThree/Twenty/Profiles.lean) specifies the integer incidence table, and [Boxes](../SquarePacking/Piercing/SideThree/Twenty/Boxes.lean) specifies the centre subdivision and signed violations. [Reproduction commands](verification.md#twenty-ordinary-marks)

</details>

## Related problems

The [interval bounds](related-problems.md#twelve-steps-and-the-envelope) use the same two geometric hypotheses, `CornerTest` and `ChainTest`. The [finite layouts](../verification/external/steps/README.md) differ. The 12-step bound needs 157 tiles at side strictly below 13. The 20-step bound needs 423 tiles at side strictly below 21.

```lean
import SquarePacking.Deficiency.Steps.Envelope
open SquarePacking.Deficiency.Steps

#check twelve
#check twenty
```

See [Lean coverage](related-problems.md#lean-coverage) for the arguments that still need proofs, including the sloping seam and the repair of a rotated lattice.

## Adding or moving a proof

Use a short topic module for the theorem statements. Put intermediate proofs in its subdirectory. Import a shared lemma from the smallest module that provides it. For example, the [general fixed-deletion theorem](../SquarePacking/HypercubePacking.lean#L180) applies in every dimension from two onwards, including dimension three.

Before adding a lemma, check whether one of these operations already fits the proof.

| Task | Shared declaration |
| --- | --- |
| Keep the first $m$ tiles of a packing | [`Packing.firstTiles`](../SquarePacking/Geometry/Basic.lean#L228) |
| Keep the orientation bound or allow more angles | [`Packing.UsesAtMost.firstTiles`](../SquarePacking/WastedSpace/Orientations.lean#L33) and [`.mono`](../SquarePacking/WastedSpace/Orientations.lean#L27) |
| Extract exactly the requested number of tiles from a construction | [`Fits.toPackingExact`](../SquarePacking/WastedSpace/Staircase/Regions.lean#L231) |
| Express the difference between grid area and strict packing count as $D(k)$ or $c^\ast(k)+1$ | [`packingDeficiency_real`](../SquarePacking/Deficiency/Basic.lean#L169) and [`sq_sub_strictPackingNumber`](../SquarePacking/Deficiency/Basic.lean#L202) |

1. Connect the new module to [SquarePacking.lean](../SquarePacking.lean) through its topic. Run `lean --run verification/Imports.lean` to check the source graph.
2. Build the affected topic. For a new public claim, record the exact hypotheses in [Signatures.lean](../verification/Signatures.lean) and check the dependencies in [Axioms.lean](../verification/Axioms.lean).
3. Update the subject page, including declaration links. If the proof uses external computation, document the mathematical input, how the program tests it and how to reproduce the check.
