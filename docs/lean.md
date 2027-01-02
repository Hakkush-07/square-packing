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
| [Wasted space](#wasted-space) | [`WastedSpace`](../SquarePacking/WastedSpace.lean) | [Sharp coefficient at fixed fractional part](wasted-space.md#the-cost-of-half-a-unit-in-square-packing) |
| [Grid deficiency](#grid-deficiency) | [`Deficiency.SharpLimit`](../SquarePacking/Deficiency/SharpLimit.lean) | Unconditional lower bound. [The exact limits use Hosono’s upper bound](grid-deficiency.md#the-limiting-grid-deficiency) |
| [Rectangle deficiency](#rectangle-deficiency) | [`Deficiency.Rectangle.Uniform`](../SquarePacking/Deficiency/Rectangle/Uniform.lean) | [Sharp cost of shortening either side](grid-deficiency.md#rectangle-deficiency) and [comparison with a square](grid-deficiency.md#shrinking-one-side-of-a-square) |
| [Adding squares to a grid](#adding-squares-to-a-grid) | [`AddingSquares`](../SquarePacking/AddingSquares.lean) | [Side increase for extra tiles](adding-squares.md) |
| [Orientations and tilt](#orientations-and-tilt) | [`Orientations`](../SquarePacking/Orientations.lean) | [Optimal angles and tilt counts](orientations.md) |
| [Covering measures](#covering-measures) | [`Covering`](../SquarePacking/Covering.lean) | [Fractional duality, finite orientation lists and bounded savings](covering-measures.md) |
| [Finite square packings](#finite-square-packings) | [`Finite.EightDeletions`](../SquarePacking/Finite/EightDeletions.lean) | [Exact values and bounds by count](finite-square-packing.md) |
| [Göbel packings](#göbel-packings) | [`Finite.Goebel.Cutoffs`](../SquarePacking/Finite/Goebel/Cutoffs.lean) | [Improving staircases and strips](goebel-packings.md) |
| [Rectangle packing](#rectangle-packing) | [`WastedSpace.TwoSided`](../SquarePacking/WastedSpace/TwoSided.lean) · [`Finite.Narrow`](../SquarePacking/Finite/Narrow.lean) | [Shrinking both sides](wasted-space.md#two-sided-rectangle-waste) · [Height at a given width](square-packing.md#narrow-rectangles) |
| [Square covering](#square-covering) | [`SquareCovering`](../SquarePacking/SquareCovering.lean) | [Three ranges of excess, the sharp coefficient and strict enlargement](square-covering.md) |
| [Cube packing](#cube-packing) | [`CubePacking.SixFace`](../SquarePacking/CubePacking/SixFace.lean) | [Finite counts](finite-cube-packing.md) and [wasted volume](cubic-asymptotics.md) |
| [Hypercube packing](#hypercube-packing) | [`HypercubePacking.OneDeletion`](../SquarePacking/HypercubePacking/OneDeletion.lean) | [Deleting one tile](hypercube-packing.md) |
| [Unavoidable sets and piercing](#unavoidable-sets-and-piercing) | [`Piercing`](../SquarePacking/Piercing.lean) | [Finite boxes](unavoidable-sets.md) and [planar density](piercing-density.md) |
| [Centered square averages](#centered-square-averages) | [`HardyLittlewood`](../SquarePacking/HardyLittlewood.lean) | [Periodic lower bound for the maximal inequality](../byproducts/hardy-littlewood/README.md) |
| [Related problems](#related-problems) | [`Deficiency.Steps.Envelope`](../SquarePacking/Deficiency/Steps/Envelope.lean) | [Extending a compressed packing](related-problems.md#twelve-steps-and-the-envelope) |

## Wasted space

The first theorem gives the exact limit of $W(k+1/2)/k^{3/5}$. The next two give the leading term and both ratio limits at any fixed $0<r<1$, for unrestricted packings and for at most four orientations. The earlier order proofs are independent of these sharp limits.

```lean
import SquarePacking.WastedSpace
open SquarePacking.WastedSpace

#check halfInteger_waste_limit
#check minimumWaste_fixed_fraction_asymptotic
#check fixed_fraction_waste_limits
#check halfInteger_three_fifths_theta
#check uniformWaste_three_fifths
#check straight_line_energy
```

<details>
<summary>Proofs of the asymptotic and finite waste bounds</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| [How much area is wasted?](wasted-space.md) | [WastedSpace](../SquarePacking/WastedSpace.lean) | [Geometry](../SquarePacking/Geometry/), [Transport](../SquarePacking/Transport/) and [Fourier](../SquarePacking/Fourier/) are shared with the deletion argument. See [how the proof gives the exponent](wasted-space.md#why-the-exponent-is-three-fifths). |
| [How much tilt must a straight line see?](wasted-space.md#how-much-tilt-must-a-straight-line-see) | [Straight-line energy](../SquarePacking/WastedSpace/SharpWaste.lean#L76) | [Sign of the exit error](../SquarePacking/WastedSpace/SharpWaste/Phase.lean#L44), [integrated shortfall](../SquarePacking/WastedSpace/SharpWaste/LossBound.lean#L24), [quadratic comparison](../SquarePacking/WastedSpace/SharpWaste/Secant.lean#L74) and [signed smoothing error](../SquarePacking/WastedSpace/SharpWaste/SignedError.lean#L39) |
| How do the estimates change just below an integer? | [Relative line energy](../SquarePacking/WastedSpace/BelowInteger/Sections.lean#L39) and [packing along a bent wall](../SquarePacking/WastedSpace/BelowInteger/Bends.lean#L107) | [Capped phase error](../SquarePacking/WastedSpace/BelowInteger/Lines.lean#L53), [straight strips](../SquarePacking/WastedSpace/BelowInteger/Strip.lean#L103) and [summing the loss across bends](../SquarePacking/WastedSpace/BelowInteger/Panels.lean#L55) |
| [How close to the next integer is the leading term sharp?](wasted-space.md#relative-waste-near-the-next-integer) | [Relative waste](../SquarePacking/WastedSpace/BelowInteger/Relative.lean#L43) and [cost of beating the grid](../SquarePacking/WastedSpace/BelowInteger/Extra.lean#L97) | [Paired paths](../SquarePacking/WastedSpace/BelowInteger/ComparisonPairs.lean#L26), [common contact budget](../SquarePacking/WastedSpace/BelowInteger/Contacts.lean#L26), [rescaled span test](../SquarePacking/WastedSpace/BelowInteger/SpanEnergy.lean#L23) and [both directions](../SquarePacking/WastedSpace/BelowInteger/AllSpans.lean#L28) |
| [How is the relative upper bound attained?](wasted-space.md#relative-waste-near-the-next-integer) | [Relative upper bound](../SquarePacking/WastedSpace/BelowInteger/Upper.lean#L114) and [finite construction](../SquarePacking/WastedSpace/BelowInteger/Construction.lean#L84) | [Clipped block](../SquarePacking/WastedSpace/BelowInteger/Block.lean#L40), [sequence of cuts](../SquarePacking/WastedSpace/BelowInteger/Schedule.lean#L40), [cost of each end](../SquarePacking/WastedSpace/BelowInteger/EndLimit.lean#L86) and [scales after rounding](../SquarePacking/WastedSpace/BelowInteger/BandScales.lean#L48) |
| [How closely must nearby tiles agree?](wasted-space.md#how-closely-must-nearby-tiles-agree) | [Reference angle on a square](../SquarePacking/WastedSpace/SharpWaste/LocalAngle.lean#L25), [finite packings](../SquarePacking/WastedSpace/SharpWaste/Centers.lean#L50) | [Row and column estimates](../SquarePacking/WastedSpace/SharpWaste/Poincare.lean#L61), [test on a unit tile](../SquarePacking/WastedSpace/SharpWaste/TileMean.lean#L57), [angular diameter](../SquarePacking/WastedSpace/SharpWaste/AngleBranch.lean#L25) and [cost of moving the center](../SquarePacking/WastedSpace/SharpWaste/MovingMean.lean#L71) |
| [How much can the phase change along a rotated line?](wasted-space.md#how-much-can-the-phase-change-along-a-rotated-line) | [Variation and line averages](../SquarePacking/WastedSpace/SharpWaste/RotatedProfiles.lean#L72) | [Jump cost](../SquarePacking/WastedSpace/SharpWaste/JumpCost.lean#L30), [arbitrary frame](../SquarePacking/WastedSpace/SharpWaste/RotatedVariation.lean#L83), [pointwise deviation](../SquarePacking/WastedSpace/SharpWaste/Profile.lean#L44) and [transfer to physical coordinates](../SquarePacking/WastedSpace/SharpWaste/AffineTransfer.lean#L27) |
| [When does one affine phase fit every row?](wasted-space.md#when-does-one-affine-phase-fit-every-row) | [Local estimate](../SquarePacking/WastedSpace/SharpWaste/AffineEstimate.lean#L28) and [finite packing](../SquarePacking/WastedSpace/SharpWaste/PackingAffine.lean#L67) | [Tile comparison](../SquarePacking/WastedSpace/SharpWaste/DiagonalTile.lean#L63), [diagonal test](../SquarePacking/WastedSpace/SharpWaste/DiagonalBound.lean#L51), [horizontal oscillation](../SquarePacking/WastedSpace/SharpWaste/HorizontalTest.lean#L82), [unit constant](../SquarePacking/WastedSpace/SharpWaste/ConstantProfile.lean#L97) and [smoothed tilt](../SquarePacking/WastedSpace/SharpWaste/VectorField.lean#L76) |
| [Tilt bands and moments](wasted-space.md#how-much-area-can-a-tilt-band-occupy) | [Every positive threshold](../SquarePacking/WastedSpace/SharpWaste/AllTilts.lean#L22), [smoothed tail](../SquarePacking/WastedSpace/SharpWaste/SmoothedTail.lean#L31) and [two moments](../SquarePacking/WastedSpace/SharpWaste/TiltBudget.lean#L61) | [Phase separation](../SquarePacking/WastedSpace/SharpWaste/Flatness.lean#L23), [tapered weight](../SquarePacking/WastedSpace/SharpWaste/TaperShift.lean#L55), [prediction](../SquarePacking/WastedSpace/SharpWaste/TaperPrediction.lean#L50), [band energy](../SquarePacking/WastedSpace/SharpWaste/BandBound.lean#L45) and [smoothing error](../SquarePacking/WastedSpace/SharpWaste/FieldBounds.lean#L85) |
| [Column shifts and pairs of rows](wasted-space.md#how-does-the-phase-change-along-a-column) | [Both shifts along a straight column](../SquarePacking/WastedSpace/SharpWaste/StraightRatio.lean#L22) and [comparison between rows](../SquarePacking/WastedSpace/SharpWaste/SeparatedPairs.lean#L46) | [Vertical flatness](../SquarePacking/WastedSpace/SharpWaste/MiddleColumns.lean#L21), [transport between rows](../SquarePacking/WastedSpace/SharpWaste/SlabTransport.lean#L23), [slope detection](../SquarePacking/WastedSpace/SharpWaste/ThreeShifts.lean#L70) and [two marginal bounds](../SquarePacking/WastedSpace/SharpWaste/Marginals.lean#L36) |
| [Moving windows](wasted-space.md#how-long-can-a-phase-fit-persist) | [Tilt control](../SquarePacking/WastedSpace/SharpWaste/WindowTilt.lean#L25), [phase propagation](../SquarePacking/WastedSpace/SharpWaste/PackingWindow.lean#L25) and [restart cost](../SquarePacking/WastedSpace/SharpWaste/PackingRestart.lean#L38) | [Lateral contacts](../SquarePacking/WastedSpace/SharpWaste/WindowEdges.lean#L29), [buffered holes](../SquarePacking/WastedSpace/SharpWaste/WindowHoles.lean#L74), [phase error](../SquarePacking/WastedSpace/SharpWaste/WindowResidual.lean#L57) and [finite partition](../SquarePacking/WastedSpace/SharpWaste/RestartPartition.lean#L111) |
| [Selecting windows](wasted-space.md#how-long-can-a-phase-fit-persist) | [Long windows](../SquarePacking/WastedSpace/SharpWaste/LongScale.lean#L104), [eligible rows](../SquarePacking/WastedSpace/SharpWaste/EligibleRows.lean#L23) and [piece count](../SquarePacking/WastedSpace/SharpWaste/SelectedCount.lean#L51) | [Budget on entering labels](../SquarePacking/WastedSpace/SharpWaste/LabelBudget.lean#L38), [short fits](../SquarePacking/WastedSpace/SharpWaste/ShortTraces.lean#L30), [separation](../SquarePacking/WastedSpace/SharpWaste/LongWindow.lean#L23) and [anchor charge](../SquarePacking/WastedSpace/SharpWaste/AnchorCharge.lean#L23) |
| [Comparing sections](wasted-space.md#how-long-can-a-phase-fit-persist) | [Common slope](../SquarePacking/WastedSpace/SharpWaste/SelectedSlope.lean#L32) and [comparison costs](../SquarePacking/WastedSpace/SharpWaste/ComparisonCost.lean#L51) | [Normalized error](../SquarePacking/WastedSpace/SharpWaste/SlopeScale.lean#L26), [weighted average](../SquarePacking/WastedSpace/SharpWaste/Comparison.lean#L82) and [trims](../SquarePacking/WastedSpace/SharpWaste/SelectedCount.lean#L110) |
| [Staggered rows and long contacts](wasted-space.md#how-can-both-directions-share-the-same-waste) | [Row persistence](../SquarePacking/WastedSpace/SharpWaste/Charging/PackingPersistence.lean#L22), [slab selection](../SquarePacking/WastedSpace/SharpWaste/Charging/WindowSlabs.lean#L29) and [joint finite estimate](../SquarePacking/WastedSpace/SharpWaste/Charging/Accuracy.lean#L56) | [Upper row fit](../SquarePacking/WastedSpace/SharpWaste/Charging/UpperLift.lean#L22), [slab variation](../SquarePacking/WastedSpace/SharpWaste/Charging/InterfaceVariation.lean#L24), [contact area](../SquarePacking/WastedSpace/SharpWaste/Charging/JointCharge.lean#L81) and [contact matching](../SquarePacking/WastedSpace/SharpWaste/Charging/Assigned.lean#L53) |
| [Common variation budget](wasted-space.md#how-can-both-directions-share-the-same-waste) | [Whole intervals](../SquarePacking/WastedSpace/SharpWaste/Charging/CommonCharge.lean#L56), [six terms](../SquarePacking/WastedSpace/SharpWaste/Charging/SixTerms.lean#L24), [uniform choices](../SquarePacking/WastedSpace/SharpWaste/Charging/Stage.lean#L24) and [limit](../SquarePacking/WastedSpace/SharpWaste/Charging/Limit.lean#L40) | [Window inputs](../SquarePacking/WastedSpace/SharpWaste/Charging/Prepare.lean#L43), [endpoint averages](../SquarePacking/WastedSpace/SharpWaste/Charging/Endpoint.lean#L36), [derivative bound](../SquarePacking/WastedSpace/SharpWaste/Charging/SmoothPrice.lean#L74), [variation split](../SquarePacking/WastedSpace/SharpWaste/Charging/VariationSplit.lean#L75) and [physical measure](../SquarePacking/WastedSpace/SharpWaste/Charging/Physical.lean#L89) |
| [Selecting and charging restart pieces](wasted-space.md#how-long-can-a-phase-fit-persist) | [Both families](../SquarePacking/WastedSpace/SharpWaste/Spans/CommonScale.lean#L97), [selection in either direction](../SquarePacking/WastedSpace/SharpWaste/Spans/Directions.lean#L28) and [trim losses](../SquarePacking/WastedSpace/SharpWaste/Spans/Guaranteed.lean#L58) | [Internal ends](../SquarePacking/WastedSpace/SharpWaste/Spans/Allocation.lean#L60), [section mass](../SquarePacking/WastedSpace/SharpWaste/Spans/JointSections.lean#L26) and [joint budget](../SquarePacking/WastedSpace/SharpWaste/Spans/JointBudget.lean#L37) |
| [Signed returns and the sharp coefficient](wasted-space.md#where-does-the-sharp-coefficient-come-from) | [Path pairs](../SquarePacking/WastedSpace/SharpWaste/Spans/ComparisonPairs.lean#L24), [energy](../SquarePacking/WastedSpace/SharpWaste/Spans/EnergyBudget.lean#L38), [signed return](../SquarePacking/WastedSpace/SharpWaste/Spans/JumpBudget.lean#L34) and [finite error bound](../SquarePacking/WastedSpace/SharpWaste/Spans/FiniteEnergy.lean#L82) | [Four spans](../SquarePacking/WastedSpace/SharpWaste/Spans/AllSpans.lean#L83), [minimum](../SquarePacking/WastedSpace/SharpWaste/Spans/Minimum.lean#L54), [both asymptotics](../SquarePacking/WastedSpace.lean#L105), [ratio limits](../SquarePacking/WastedSpace.lean#L127) and [half-integer limit](../SquarePacking/WastedSpace.lean#L136) |
| [Waste throughout the row](wasted-space.md#one-formula-across-the-row) | [Uniform formula](../SquarePacking/WastedSpace/Row.lean#L20) · [Moving fractional parts](../SquarePacking/WastedSpace/Row.lean#L29) · [Range of limits](../SquarePacking/WastedSpace/Row.lean#L79) | [Energy on an interval](../SquarePacking/WastedSpace/SharpWaste/Spans/LineLower.lean#L31), [span tests on varying boards](../SquarePacking/WastedSpace/SharpWaste/Spans/AllSpans.lean#L25), [interior lower bound](../SquarePacking/WastedSpace/Row/Interior.lean#L25) and [all extra-tile packings](../SquarePacking/WastedSpace/Row/Uniform.lean#L21). |
| [Critical scale above an integer](wasted-space.md#just-above-an-integer) | [Slit reserve](../SquarePacking/WastedSpace/Transition/ClearedSlits.lean#L22), [trimmed returns](../SquarePacking/WastedSpace/Transition/TrimReturn.lean#L18), [protected contacts](../SquarePacking/WastedSpace/Transition/ProtectedCharge.lean#L18), [common cost bound](../SquarePacking/WastedSpace/Transition/ContactBudget.lean#L43) and [geometric selection](../SquarePacking/WastedSpace/Transition/GeometricSelection.lean#L95) | [Finite scaled shifts](../SquarePacking/WastedSpace/Transition.lean#L70), [diverging scaled shifts](../SquarePacking/WastedSpace/Transition.lean#L115), [exact capacity below the crossover](../SquarePacking/WastedSpace/Transition.lean#L91) and [bound on extra tiles](../SquarePacking/WastedSpace/Transition/ClearedSlits.lean#L82). |
| What do six slicing directions control? | [Slicing](../SquarePacking/WastedSpace/Slicing.lean) | [Angular energy](../SquarePacking/WastedSpace/Slicing/Energy.lean) from [local inputs](../SquarePacking/WastedSpace/Slicing/Sites.lean) and a [periodic detector](../SquarePacking/WastedSpace/Slicing/Detector.lean) |
| What is the sharp half-integer minimum? | [Half-integers](../SquarePacking/Finite/HalfIntegers.lean) | [Measure bound](../SquarePacking/Finite/Measure.lean), [periodic regions](../SquarePacking/Finite/Periodic.lean), [rectangles](../SquarePacking/Finite/Rectangles.lean) and [enlargement](../SquarePacking/Finite/Envelope.lean) |
| When does beating the grid cost more than five? | [Grid](../SquarePacking/Finite/Grid.lean) | [Local certificates and cited bounds](../SquarePacking/Finite/Endpoints.lean) |

The [sharp finite minimum](wasted-space.md#how-little-can-half-a-unit-cost) uses six board certificates and a periodic density bound. [Patches](../SquarePacking/Finite/Patches.lean) derives both from the array and placement checks and planar Brunn–Minkowski. The rectangle and enlargement arguments use the [same measure](../SquarePacking/Finite/Patches/Measure.lean) as the wall estimate.

The grid theorems take `GridCertificates` for twelve local boards and `CitedBounds` for 32 survey inequalities. Callers with the full fifteen-board `Certificates` can pass it directly. Lean applies `Certificates.grid` to select the twelve boards. [Grid certificates](../SquarePacking/Finite/Endpoints.lean#L50) · [Verification guide](verification.md#finite-squares-and-half-integer-rectangles)

</details>

## Grid deficiency

`packingDeficiency k` is the minimum number $D(k)$ of deletions that allow a smaller square. For $k\ge1$, `cStar k` is the last count that still forces side $k$, so $c^\ast(k)=D(k)-1$. The [sharp lower bound](../SquarePacking/Deficiency/WallSequence.lean#L66) is unconditional. The constant [`Wall.critical`](../SquarePacking/Deficiency/Wall.lean#L24) is $64/18^{3/8}$. The [exact limits](grid-deficiency.md#the-limiting-grid-deficiency) take one upper estimate as a hypothesis.

```lean
import SquarePacking.Deficiency.SharpLimit
open SquarePacking SquarePacking.Deficiency Filter
open scoped Topology

#check WallSequence.critical_le_liminf
#check SharpLimit.grid_liminf
#check SharpLimit.threshold_limsup
#check SharpLimit.critical_between

example : ∀ᶠ k : ℕ in atTop, minimumSide (k ^ 2 - ⌊21 * (k : ℝ) ^ (3 / 8 : ℝ)⌋₊) = k :=
  SharpLimit.below (by norm_num) SharpLimit.critical_between.1

example (upper : limsup Thresholds.gridRatio atTop ≤ Wall.critical) :
    Tendsto Thresholds.normalized atTop (𝓝 (9 / 32768)) :=
  SharpLimit.threshold_limit upper
```

The first example rules out strict compression with $\lfloor21k^{3/8}\rfloor$ deletions for all sufficiently large $k$. The second gives the limiting coefficient of $K(d)$ under the [upper estimate from Hosono’s Theorem 2](verification.md#the-limiting-grid-deficiency). [`grid_limsup_of_hosono`](../SquarePacking/Deficiency/SharpLimit/Bounds.lean#L52) derives `upper` from the stated error bound. The same hypothesis gives [both grid limits](../SquarePacking/Deficiency/SharpLimit.lean#L27), the [ratio and mean gap](../SquarePacking/Deficiency/SharpLimit.lean#L53) and [strict compression with coefficient 22](../SquarePacking/Deficiency/SharpLimit.lean#L77).

<details>
<summary>Following the lower bound from a packing to the wall inequality</summary>

| [Paper](../papers/the-limiting-grid-deficiency-in-square-packing.pdf) | Lean proof |
| --- | --- |
| §5. Choose a dividing column before testing the two intervals | [Translated labels](../SquarePacking/Deficiency/StripCover/Scan.lean#L69) · [Ordered covering on both axes](../SquarePacking/Deficiency/OrderedCover.lean#L70) |
| §§6–10. Bound the area used in both directions together | [Slope on an upper row](../SquarePacking/Deficiency/ShortSlope/Estimate.lean#L31) · [Simultaneous area bound](../SquarePacking/Deficiency/PhysicalWindows.lean#L28) |
| §§11–12. Charge changes between sampled tilts | [Wall costs](../SquarePacking/Deficiency/WallAllocation.lean) · [Local jump bound](../SquarePacking/Deficiency/WallSequence/Passage.lean#L32) · [Sampled profiles](../SquarePacking/Deficiency/WallSequence/Local.lean#L83) |
| §13. Optimize over the four walls | [Open lists](../SquarePacking/Deficiency/OpenList.lean#L91) · [Product inequality](../SquarePacking/Deficiency/Wall/Product.lean#L79) · [Scalar optimization](../SquarePacking/Deficiency/Wall.lean#L52) · [Liminf for actual packings](../SquarePacking/Deficiency/WallSequence.lean#L66) |

The [board construction](../SquarePacking/Deficiency/WallSequence/Choose.lean#L26) measures [all four wall costs together](../SquarePacking/Deficiency/WallSequence/Board.lean#L132). It preserves the original packing’s containment and waste, whether the tiles fit in a [smaller square](../SquarePacking/Deficiency/WallSequence/Choose.lean#L74) or only the [width must decrease](../SquarePacking/Deficiency/Rectangle/Boards.lean#L39). The [mesh inequality](../SquarePacking/Deficiency/WallSequence/Passage.lean#L65) uses profiles on both axes but needs [ordered passages](../SquarePacking/Deficiency/WallSequence/Limits.lean#L25) only along the selected wall. For a smaller square, [both directions are available](../SquarePacking/Deficiency/WallSequence/Limits.lean#L54).

Even an arbitrarily small decrease in width leaves room for [at most $k-1$ central chords](../SquarePacking/Deficiency/StripCover/Peak.lean#L84) on a horizontal line, since each has length at least one. This gives [ordered covering on rows](../SquarePacking/Deficiency/OrderedCover.lean#L43) at full height $k$. The [row estimates](../SquarePacking/Deficiency/WallSequence/Limits.lean#L69) suffice for the [bottom and top wall inequalities](../SquarePacking/Deficiency/WallSequence/Passage.lean#L80). Vertical profiles still control variation.

</details>

The following two theorems give the [sharp order of the threshold](../SquarePacking/Deficiency/Asymptotics.lean#L33) and the [limit points of $D(k)/k^{3/8}$](../SquarePacking/Deficiency/Asymptotics.lean#L58).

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

For the [cost of shortening one side](#rectangle-deficiency), the same area comparison applies. Only the bottom and top walls need the horizontal test.

For [fixed deletions](grid-deficiency.md#fixed-deletion-thresholds), `Deficiency.deletionThreshold d` is $K(d)$ and `Deficiency.tailMinimum k` is the least $c^\ast(n)$ for $n\ge k$. The [basic theory](../SquarePacking/Deficiency/Thresholds/Basic.lean) derives existence from `tendsto_cStar`. The [propagation proofs](../SquarePacking/Deficiency/Thresholds/Propagation.lean) and [finite applications](../SquarePacking/Deficiency/Thresholds/Finite.lean) separate the [geometric and packing inputs](verification.md#fixed-deletion-thresholds).

```lean
import SquarePacking.Deficiency.Thresholds
open SquarePacking.Deficiency

#check Thresholds.le_iff_minimumSide
#check Thresholds.inverse
#check Thresholds.last_failure
#check Thresholds.superadditive
#check Thresholds.nineteen_mul
#check Thresholds.deletionThreshold_theta
#check Thresholds.tendsto_iff
#check Thresholds.limit_points
#check Thresholds.gap_limsup
#check Thresholds.dyadic_jumps
#check Thresholds.quadratic_lower
#check Thresholds.effective_upper
#check Thresholds.large_upper
#check Thresholds.hosono_liminf
#check Thresholds.Example.jumps
```

In [`Thresholds`](../SquarePacking/Deficiency/Thresholds.lean), `gridRatio` and `tailRatio` divide $c^\ast(k)$ and its tail minimum by $k^{3/8}$. Here `Thresholds.normalized` means $K(d)/d^{8/3}$, while `Coefficients.normalized` means $D(k)/k^{3/8}$. The [limit equivalence for $D$](../SquarePacking/Deficiency/Thresholds/Limits.lean#L124) connects the two. [`large_gaps`](../SquarePacking/Deficiency/Thresholds/Gaps.lean#L70) gives the gap estimate over the reals if you want to avoid the extended-real limsup.

[`Explicit`](../SquarePacking/Deficiency/Thresholds/Explicit.lean) gives bounds for individual deletion counts and exact integer tests for rounding. [`three_lower`](../SquarePacking/Deficiency/Thresholds/Three.lean#L17) inverts the three-orientation bound at the first guaranteed side. [`Numerical`](../SquarePacking/Deficiency/Thresholds/Numerical.lean) converts [coefficient hypotheses](verification.md#fixed-deletion-thresholds) into endpoint and gap bounds. [`Example`](../SquarePacking/Deficiency/Thresholds/Example.lean) defines a separate subadditive cost whose inverse jumps at powers of eight.

<details>
<summary>Compression, coefficient estimates and explicit bounds</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| [When can a square grid shrink?](grid-deficiency.md) | [Lower bound and left limit](../SquarePacking/Deficiency.lean) · [Matching bounds for packings](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78) | [Compression](../SquarePacking/Deficiency/Compression.lean) · [Chord counting](../SquarePacking/Deficiency/ChordCounting.lean) · [Four-orientation construction](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33) |
| Which steps in the earlier coefficient arguments are formalized? | [Deficiency.Coefficients](../SquarePacking/Deficiency/Coefficients.lean) and [limit points](../SquarePacking/Deficiency/Coefficients/Limits.lean) | [Path certificate](../SquarePacking/Deficiency/Coefficients/Paths.lean), [four-wall optimization](../SquarePacking/Deficiency/Coefficients/Budget.lean), [split contacts](../SquarePacking/Deficiency/Coefficients/Charging.lean), [middle angles](../SquarePacking/Deficiency/Coefficients/Middle.lean), [signed blocks](../SquarePacking/Deficiency/Coefficients/Blocks.lean) and [remaining assumptions](verification.md#deficiency-coefficients) |
| What explicit lower bound holds for all grids? | [Effective deficiency](../SquarePacking/Deficiency/Effective/Bound.lean) | [Radius comparison](../SquarePacking/Deficiency/Effective/Projection.lean), [finite rates](../SquarePacking/Deficiency/Effective/Levels.lean), [Fourier scale](../SquarePacking/Deficiency/Effective/Tail.lean) and [remaining assumptions](verification.md#effective-deficiency) |
| How fast can the deletion threshold increase? | [Envelope and interval bounds](../SquarePacking/Deficiency/Steps/Envelope.lean) | [Corner](../SquarePacking/Deficiency/Steps/Corner.lean), [border](../SquarePacking/Deficiency/Steps/Join.lean), [overlap](../SquarePacking/Deficiency/Steps/Overlap.lean) and [external inputs](../verification/external/steps/README.md) |

</details>

## Rectangle deficiency

On an integer grid, [shortening either side](grid-deficiency.md#rectangle-deficiency) means one side must decrease and the other may stay fixed. In `SquarePacking`, `horizontalDeficiency n k` counts the deletions needed to reduce the width, `rectangleDeficiency a b` takes the cheaper direction and `cStarRect a b` is one less. For the count when **both** sides must decrease, see [`strictRectPackingNumber`](#rectangle-packing).

**Lower bound for every width.** [`Directional`](../SquarePacking/Deficiency/Rectangle/Directional.lean#L22) proves the sharp lower coefficient [`kappa`](../SquarePacking/Deficiency/Rectangle/Scales.lean#L26) without a construction hypothesis. Here the width can be any positive integer function of the height.

```lean
import SquarePacking.Deficiency.Rectangle.Directional
open SquarePacking SquarePacking.Deficiency.Rectangle Filter

#check horizontal_lower
#check rectangle_lower
#check cStarRect_lower

example (width : ℕ → ℕ) (hw : ∀ k, 0 < width k) {c : ℝ} (hc : c < kappa) :
    ∀ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ (3 / 8 : ℝ) < horizontalDeficiency (width k) k :=
  (horizontal_lower hc).mono fun k h => h (width k) (hw k)
```

**Matching limits.** [`Uniform`](../SquarePacking/Deficiency/Rectangle/Uniform.lean#L34) takes [`HosonoBand`](verification.md#the-right-band-estimate), the packing in the right band and the loss estimate at one end. `horizontal_uniform` starts at `Band.width k`. In `rectangle_uniform` a single threshold on the shorter side works for both counts and every aspect ratio. The example compares the last unsuccessful counts on the rectangle and the square.

```lean
import SquarePacking.Deficiency.Rectangle.Uniform
open SquarePacking SquarePacking.Deficiency.Rectangle Filter

#print HosonoBand
#check horizontal_uniform
#check rectangle_uniform
#check cStarRect_uniform

example (band : HosonoBand) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℕ, k ≤ a →
      |(cStarRect a k : ℝ) - (cStarRect k k : ℝ)| < ε * (k : ℝ) ^ (3 / 8 : ℝ) :=
  uniform_diagonal_gap band he
```

| Question | Import after `SquarePacking.Deficiency.` | Declarations and inputs |
| --- | --- | --- |
| How fast do both counts grow? | [`Rectangle`](../SquarePacking/Deficiency/Rectangle.lean) | [`rectangle_three_eighths_bounds`](../SquarePacking/Deficiency/Rectangle.lean#L64) bounds both counts above and below without a cited estimate. [`rectangleDeficiency_stabilizes`](../SquarePacking/Deficiency/Rectangle.lean#L117) identifies the eventual cost at fixed height. |
| How does this match Daniel’s definition? | [`Rectangle.Daniel`](../SquarePacking/Deficiency/Rectangle/Daniel.lean#L14) | `SquarePacking.gridOptimalRect_iff` relates `GridOptimalRect` to `cStarRect`. |
| Where does the upper bound enter? | [`Rectangle.Upper`](../SquarePacking/Deficiency/Rectangle/Upper.lean#L24) | `horizontal_upper`, `diagonal_upper` and `rectangle_upper` use `HosonoBand`. Lean checks the [width asymptotic](../SquarePacking/Deficiency/Rectangle/Scales.lean#L142) and [rounding](../SquarePacking/Deficiency/Rectangle/Optimization.lean#L139). |
| How does the square case determine which side shrinks first? | [`Rectangle.Lower`](../SquarePacking/Deficiency/Rectangle/Lower.lean#L44) · [`Rectangle.Diagonal`](../SquarePacking/Deficiency/Rectangle/Diagonal.lean#L20) | `diagonal_liminf` and `diagonal_cStar_liminf` are unconditional. The matching limits and [`longer_side_first`](../SquarePacking/Deficiency/Rectangle/Diagonal.lean#L87) use `HosonoBand`. |
| How do the costs of shrinking one and both sides compare? | [`Rectangle.Ratio`](../SquarePacking/Deficiency/Rectangle/Ratio.lean#L34) | `diagonal_ratio` and `diagonal_cStar_ratio` also take the [ordinary square upper estimate](verification.md#the-limiting-grid-deficiency). |

<details>
<summary>Following the proof for arbitrarily wide rectangles</summary>

| [Sharp grid deficiency in rectangles](../papers/sharp-grid-deficiency-in-rectangles.pdf) | Where the width is controlled in Lean |
| --- | --- |
| §3. Small angles | [Projection](../SquarePacking/Deficiency/Rectangle/Projection.lean#L19) bounds the contribution of inclinations below $1/k$ for waste at most $E$. [Doubling the angle scale](../SquarePacking/Deficiency/Rectangle/SmallAngles.lean#L74) gives [capped energy](../SquarePacking/Deficiency/Rectangle/Moments.lean#L29) of size $O(E^2s+E+\sqrt{k})$ at cutoff $s^2$, uniformly for $n\ge k$. |
| §4. Rows and columns | [Averaging over a strip](../SquarePacking/Deficiency/Rectangle/Strips.lean#L94) bounds the energy independently of the path length. [The same strips](../SquarePacking/Deficiency/Rectangle/UniformBlocks.lean#L82) supply [columns of original tiles](../SquarePacking/Deficiency/Rectangle/Blocks.lean#L67). |
| §5. One cut per row | [Weighting by the local slopes](../SquarePacking/Deficiency/Rectangle/Trimming.lean#L52) controls the sum of the errors. [Strict width on the original board](../SquarePacking/Deficiency/Rectangle/BlockCut.lean#L55) gives the peak. [One cut](../SquarePacking/Deficiency/Rectangle/RowBounds.lean#L96) works for every test in [horizontal ordered covering](../SquarePacking/Deficiency/Rectangle/Passages.lean#L41). |
| §6. Two walls | [Vertical primitives](../SquarePacking/Deficiency/Rectangle/Primitive.lean#L91) and [capped energy](../SquarePacking/Deficiency/WallSequence/Readiness.lean#L40) allow sampling across the width $n$. The [height average](../SquarePacking/Deficiency/WallSequence/Height.lean#L45) still uses $k$. The [two-wall estimate](../SquarePacking/Deficiency/Rectangle/TwoWalls.lean#L38) gives the coefficient, and [padding](../SquarePacking/Deficiency/Rectangle/Padding.lean#L53) covers narrower boards. |

[Build targets and signature checks](verification.md#sharp-rectangle-deficiency) · [Wide rectangle estimates](verification.md#wide-rectangle-estimates)

</details>

## Adding squares to a grid

The first two theorems locate the first extra square and give the count and waste uniformly below its threshold. The next three cover larger vanishing shifts, the gap above $\sqrt{k^2+m}$ for positive $m=o(k)$ and the increase above $k$ when $m/k^{3/5}$ has a finite limit. For $1\le m\le k$, the final two bound $s(k^2+m)-k$ above and below by constant multiples of $k^{-2/5}+m/k$.

```lean
import SquarePacking.AddingSquares
open SquarePacking.WastedSpace

#check first_extra_limit
#check critical_grid_uniform
#check above_critical_waste_limit
#check sublinear_extra_limit
#check critical_count_limit
#check minimumSide_extra_lower
#check minimumSide_extra_upper
```

The [whole-row formula](wasted-space.md#one-formula-across-the-row) is uniform on $0\le r\le1$. For side lengths, `FourAngles.gridGap n` is $\lceil\sqrt n\rceil-\sqrt n$, including zero at squares. Both additive formulas hold with at most four orientations as well as without a restriction. The moving-fraction limit assumes a **positive** limiting offset. At zero use `critical_waste_limit` for finite limits of $rk^{2/5}$ and `above_critical_waste_limit` when that product tends to infinity.

```lean
import SquarePacking.WastedSpace.Row
open SquarePacking.WastedSpace

#check critical_waste_limit
#check uniform_row_waste
#check moving_fraction_waste_limits
#check waste_envelope
#check four_orientation_waste_envelope
#check uniform_side_limits
#check first_jump_largest
#check linear_addition_limit
#check starting_grid_limit
```

The [relative estimates](adding-squares.md#relative-error-near-the-next-grid) concern unrestricted packings. For waste, assume $0\le r<1$ and $(1-r)k^{3/7}\to\infty$. For the side correction take $\sqrt n=k+a$ with $0<a<1$ and $(1-a)k^{3/7}\to\infty$. The equivalent deletion range is $n=j^2-m$ with $1\le m\le 2j-2$ and $m/j^{4/7}\to\infty$.

```lean
import SquarePacking.WastedSpace.BelowInteger.Relative
import SquarePacking.WastedSpace.BelowInteger.Deletions
open SquarePacking.WastedSpace.BelowInteger

#check relative_waste
#check relative_side
#check relative_deletions
```

<details>
<summary>Proof of the grid threshold and constructions above it</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| [How much must an integer square grow to hold one more tile?](adding-squares.md#the-first-extra-square) | [Limit](../SquarePacking/WastedSpace/Transition.lean#L102) · [Asymptotic equivalent](../SquarePacking/WastedSpace/Transition.lean#L108) | [Uniform stability](../SquarePacking/WastedSpace/Transition/Stability.lean#L33), [cost of one extra tile](../SquarePacking/WastedSpace/Transition/ExactGrid.lean#L23), [exact count](../SquarePacking/WastedSpace/Transition/ExactGrid.lean#L53) and [upper bound](../SquarePacking/WastedSpace/FourAngles/FirstExtra.lean#L44). |
| [How much do positive sublinear counts cost?](adding-squares.md#the-sharp-coefficient-for-sublinear-counts) | [Gap above the area side](../SquarePacking/WastedSpace/Transition.lean#L127) · [Increase above the grid](../SquarePacking/WastedSpace/Transition.lean#L138) | [Unwrapped lines](../SquarePacking/WastedSpace/Transition/UnwrappedBound.lean#L22), [full angular cost](../SquarePacking/WastedSpace/Transition/Beyond.lean#L41), [uniform lower bound](../SquarePacking/WastedSpace/Transition/Beyond.lean#L72) and [inversion](../SquarePacking/WastedSpace/Transition/Sublinear.lean#L51). |
| [How accurate is the correction near the next grid?](adding-squares.md#relative-error-near-the-next-grid) | [Relative side law](../SquarePacking/WastedSpace/BelowInteger/Side.lean#L26) and [deletions from the next grid](../SquarePacking/WastedSpace/BelowInteger/Deletions.lean#L26) | [Size of the correction](../SquarePacking/WastedSpace/BelowInteger/Correction.lean#L58), [shifted offsets](../SquarePacking/WastedSpace/BelowInteger/Trials.lean#L45) and [bracketing the least side](../SquarePacking/WastedSpace/BelowInteger/Bracket.lean#L30) |
| [What is the correction for every count?](adding-squares.md#one-formula-for-every-count) | [Both side limits](../SquarePacking/WastedSpace/Row.lean#L39) · [Largest jump](../SquarePacking/WastedSpace/Row.lean#L54) | [Area comparison](../SquarePacking/WastedSpace/Row/Area.lean#L24), [inversion](../SquarePacking/WastedSpace/Row/Inverse.lean#L58) and [later jumps](../SquarePacking/WastedSpace/Row/Jumps.lean#L29). |
| [When does a linear addition fit?](adding-squares.md#the-starting-grid-for-linear-additions) | [Side correction](../SquarePacking/WastedSpace/Row.lean#L60) · [Least grid](../SquarePacking/WastedSpace/Row.lean#L67) · [Limit](../SquarePacking/WastedSpace/Row.lean#L73) | [Rounding](../SquarePacking/WastedSpace/Row/Linear.lean#L25) and [the last failing grid](../SquarePacking/WastedSpace/Row/StartingGrid.lean#L61). |
| [How does the order bound follow from the grid obstruction?](adding-squares.md#the-first-extra-square) | [GridThreshold](../SquarePacking/WastedSpace/GridThreshold.lean) | [Daniel’s lower bound](../vendor/evand/above-int/AboveInt/SqrtAboveInteger.lean), [two analytic estimates](../SquarePacking/WastedSpace/GridThreshold/Tests.lean), [explicit margin](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L60), [summed bound](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L116), [Fourier estimate](../SquarePacking/WastedSpace/GridThreshold/CutoffFourier.lean), [waste obstruction](../SquarePacking/WastedSpace/GridThreshold/Obstruction.lean), [side bounds](../SquarePacking/WastedSpace/GridThreshold/SideBounds.lean) and [grid plateau](../SquarePacking/WastedSpace/GridThreshold.lean#L62). |
| [What remains after subtracting the area bound above a grid?](adding-squares.md#the-uniform-additive-gap) | [Uniform gap](../SquarePacking/Finite/UniformGap.lean#L156) | [Waste just above an integer](../SquarePacking/WastedSpace/AboveGridWaste.lean#L89) and the [first extra tile](../SquarePacking/WastedSpace/OrientationThreshold.lean) |
| [Can the same tilt work for every large grid?](adding-squares.md#one-tilt-for-all-large-grids) | [Explicit angle and starting grid](../SquarePacking/Finite/Goebel/FixedTilt.lean#L37) | [Shared parameters](../SquarePacking/Finite/Goebel/Variable.lean#L149) and [sharp orders for the starting grid](../SquarePacking/Finite/GridCutoffs.lean#L90) |
| [Can the parallel stacks start earlier?](adding-squares.md#the-limit-of-parallel-stacks) | [Necessary starting grid](../SquarePacking/Finite/GridCutoffs.lean#L145) | [Irregular spacing](../SquarePacking/Finite/Goebel/StackLayout.lean#L85), [rounding at both ends](../SquarePacking/Finite/Goebel/StackRounding.lean#L70) and [band costs](../SquarePacking/Finite/Goebel/StackCutoff.lean#L91) |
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
| [How close can three orientations get?](orientations.md#how-close-can-three-orientations-get) | [ThreeAngles](../SquarePacking/WastedSpace/ThreeAngles.lean) | [Pair](../SquarePacking/WastedSpace/ThreeAngles/Pair.lean#L61), [reset](../SquarePacking/WastedSpace/ThreeAngles/Cycle.lean#L20), [wall](../SquarePacking/WastedSpace/ThreeAngles/Wall.lean#L43), [square](../SquarePacking/WastedSpace/ThreeAngles/Board.lean#L26), [upper limit](../SquarePacking/WastedSpace/ThreeAngles/Limit.lean#L33) and [comparison](../SquarePacking/WastedSpace/ThreeAngles.lean#L22). |
| [What coefficient do four orientations give?](orientations.md#a-four-orientation-upper-bound) | [FourAngles](../SquarePacking/WastedSpace/FourAngles.lean) | [Ordinary layers](../SquarePacking/WastedSpace/FourAngles/OrdinaryRun.lean#L44), [reset](../SquarePacking/WastedSpace/FourAngles/ResetRun.lean#L41), [complete wall](../SquarePacking/WastedSpace/FourAngles/Wall.lean#L40), [assembly](../SquarePacking/WastedSpace/FourAngles/BandHeight.lean#L56), [explicit error](../SquarePacking/WastedSpace/FourAngles/Upper.lean#L22) and [uniform bound](../SquarePacking/WastedSpace/FourAngles/Envelope.lean#L67). |
| [How much side length suffices for a given count?](orientations.md#upper-bounds-for-every-tile-count) | [Four-orientation side](../SquarePacking/WastedSpace/FourAngles/Inverse.lean#L105) | [Band size](../SquarePacking/WastedSpace/FourAngles/CappedScale.lean#L21), [trial side](../SquarePacking/WastedSpace/FourAngles/Trial.lean#L60), [large counts](../SquarePacking/WastedSpace/FourAngles/Inverse.lean#L28) and [the first extra square](../SquarePacking/WastedSpace/FourAngles/FirstExtra.lean#L68). |
| [What happens near an integer?](orientations.md#two-orientations-near-integers) | [TwoOrientationAbove](../SquarePacking/WastedSpace/TwoOrientationAbove.lean) and [TwoOrientationBelow](../SquarePacking/WastedSpace/TwoOrientationBelow.lean) | Sharp waste laws with two orientations, strict compression and prescribed deletions. See [bounded inclinations](../SquarePacking/WastedSpace/BoundedTilt/Energy.lean), [middle-height estimates](../SquarePacking/WastedSpace/TwoOrientationBelow/Height.lean), and [constructions](../SquarePacking/WastedSpace/TwoOrientations.lean). |
| [How many deletions suffice with two orientations?](orientations.md#deleting-tiles-from-the-grid) | [Compression](../SquarePacking/Finite/Goebel/Compression.lean) and [NearIntegers](../SquarePacking/Finite/Goebel/NearIntegers.lean) | [Waste at all real sides](../SquarePacking/WastedSpace/TwoOrientations.lean#L42), [prescribed shortfall](../SquarePacking/Finite/Goebel/NearIntegers.lean#L90) and [exact tile count](../SquarePacking/WastedSpace/TwoOrientations.lean#L103). |
| [When can two orientations be optimal?](orientations.md#noninteger-optima) | [NonintegerOptima](../SquarePacking/WastedSpace/NonintegerOptima.lean) | [Uniform construction](../SquarePacking/WastedSpace/NonintegerOptima/Upper.lean), [exact criterion](../SquarePacking/WastedSpace/NonintegerOptima/Optimal.lean), [side savings](../SquarePacking/WastedSpace/NonintegerOptima/Savings.lean) and [exceptions to every pair of inclinations](../SquarePacking/WastedSpace/NonintegerOptima/Exceptions.lean). |
| [How many orientations does strict compression need?](orientations.md#strict-compression) | [CompressionAngles](../SquarePacking/WastedSpace/CompressionAngles.lean) | Deletion orders for [three](../SquarePacking/WastedSpace/CompressionAngles/Three.lean) and [four](../SquarePacking/WastedSpace/CompressionAngles/Four.lean) orientations, the [explicit three-orientation estimate](../SquarePacking/WastedSpace/CompressionAngles/Explicit.lean), the [four required populations](../SquarePacking/WastedSpace/CompressionAngles/Populations.lean), [matching list bounds](../SquarePacking/WastedSpace/CompressionAngles/Lists.lean) and the [interval of exact side lengths](../SquarePacking/WastedSpace/CompressionAngles/Interval.lean). |
| [When does an extra tile fit with a fixed number of orientations?](orientations.md#adding-tiles-to-a-grid) | [OrientationThreshold](../SquarePacking/WastedSpace/OrientationThreshold.lean) | Matching bounds for every orientation budget and exact grid intervals for one and two angles. See [two small orientations](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean), [necessary maximum tilt](../SquarePacking/WastedSpace/OrientationThreshold/Cap.lean) and the [discrete pairing argument](../SquarePacking/WastedSpace/OrientationThreshold/Pairing.lean#L120). |

</details>

<details>
<summary>How many tiles must tilt, and by how much?</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| [How many tiles must turn?](orientations.md#how-many-tiles-must-turn) | [TiltCounts](../SquarePacking/WastedSpace/TiltCounts.lean) | [TiltScales](../SquarePacking/WastedSpace/TiltScales.lean) gives the counts with [two](../SquarePacking/WastedSpace/TiltScales.lean#L189) and [three orientations](../SquarePacking/WastedSpace/TiltScales/ThreeOrientations.lean#L76), [simultaneous populations](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L183), [both counts down to one extra tile](../SquarePacking/WastedSpace/TiltScales/Near.lean#L114) and [the fourth inclination](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L128). |
| How far can a profile dip between peaks? | [Finite interval estimate](../SquarePacking/WastedSpace/SharpWaste/Spans/PrincipalInterval.lean#L51) | A [single long window](../SquarePacking/WastedSpace/SharpWaste/Spans/PrincipalInterval.lean#L91) with variation at most $2A$ below a cutoff larger than $A$ stays above $2h-A$ between any two visits to height $h>0$. |
| [What fixes the three inclinations?](orientations.md#three-tilt-limits) | [Three orientations at the sharp coefficient](../SquarePacking/WastedSpace/SharpWaste/ThreeAngles/HighTilt.lean#L26) | [Separate tests](../SquarePacking/WastedSpace/SharpWaste/ThreeAngles/Secants.lean#L74), [a cap realized by a tile](../SquarePacking/WastedSpace/SharpWaste/ThreeAngles/SampleCap.lean#L44), [equality](../SquarePacking/WastedSpace/SharpWaste/ThreeAngles/Coefficients.lean#L85) and [stability of all six terms](../SquarePacking/WastedSpace/SharpWaste/ThreeAngles/Charges.lean#L66). |
| [Where does the middle inclination occur?](orientations.md#principal-intervals) | [Principal intervals](../SquarePacking/WastedSpace/SharpWaste/Typical/Intervals.lean#L103) | [Typical profiles](../SquarePacking/WastedSpace/SharpWaste/Typical/Profiles.lean#L144), [variation on arbitrary sets of labels](../SquarePacking/WastedSpace/SharpWaste/Typical/Excess.lean#L72), [one interval for the actual and smoothed inclinations](../SquarePacking/WastedSpace/SharpWaste/Typical/Fit.lean#L29), [agreement along paths for the same windows](../SquarePacking/WastedSpace/SharpWaste/Gap/Shared.lean#L26) and [joint choice of sections](../SquarePacking/WastedSpace/SharpWaste/Gap/CutChoice.lean#L37). |
| [Where does the largest inclination occur?](orientations.md#high-intervals) | [Two intervals on the same paths](../SquarePacking/WastedSpace/SharpWaste/Gap/PrincipalRuns.lean#L25) | [Width law](../SquarePacking/WastedSpace/SharpWaste/Gap/Clocks.lean#L55), [widths at a prescribed step](../SquarePacking/WastedSpace/SharpWaste/Gap/MeshRuns.lean#L34), [variation surplus](../SquarePacking/WastedSpace/SharpWaste/Gap/Surplus.lean#L67), [integral error](../SquarePacking/WastedSpace/SharpWaste/Gap/RunError.lean#L46), [long differences](../SquarePacking/WastedSpace/SharpWaste/Gap/LongRuns.lean#L39), [signed transverse differences](../SquarePacking/WastedSpace/SharpWaste/Gap/SpanTest.lean#L38), [common windows](../SquarePacking/WastedSpace/SharpWaste/Gap/RestartRuns.lean#L48), [low variation on projected cells](../SquarePacking/WastedSpace/SharpWaste/Gap/LowProjection.lean#L102) and localization of the [long](../SquarePacking/WastedSpace/SharpWaste/Gap/LongBounds.lean#L62) and [restarted](../SquarePacking/WastedSpace/SharpWaste/Gap/RestartLocal.lean#L30) fields. |
| [Which sections can be sampled together?](orientations.md#high-intervals) | [Common grid displacement](../SquarePacking/WastedSpace/SharpWaste/Gap/SampleRuns.lean#L30) | [Two count bounds](../SquarePacking/WastedSpace/SharpWaste/Gap/CommonShift.lean#L20), [signed width steps](../SquarePacking/WastedSpace/SharpWaste/Gap/ClockBlocks.lean#L36), [nearby exclusions](../SquarePacking/WastedSpace/SharpWaste/Gap/NearLabels.lean#L18) and [isolated blocks](../SquarePacking/WastedSpace/SharpWaste/Gap/MissingBlocks.lean#L58). |
| [How much do the sampled intervals change?](orientations.md#high-intervals) | [Measured grid on near-sharp boards](../SquarePacking/WastedSpace/SharpWaste/Gap/SampledBoards.lean#L24) and [along a sharp sequence](../SquarePacking/WastedSpace/SharpWaste/Gap/SampledSequence.lean#L23) | [Partition at common endpoints](../SquarePacking/WastedSpace/SharpWaste/Gap/TimeCuts.lean#L70), [combined variation](../SquarePacking/WastedSpace/SharpWaste/Gap/JointVariation.lean#L28), [opposite width increments](../SquarePacking/WastedSpace/SharpWaste/Gap/SpanShare.lean#L41), [separate variation bounds](../SquarePacking/WastedSpace/SharpWaste/Gap/ChainVariation.lean#L48) and [one mesh with both clocks](../SquarePacking/WastedSpace/SharpWaste/Gap/BandMesh.lean#L70). |
| [What happens between observations?](orientations.md#high-intervals) | [Occupation along a sharp sequence](../SquarePacking/WastedSpace/SharpWaste/Gap/HistorySequence.lean#L24) | [Flight times and local labels](../SquarePacking/WastedSpace/SharpWaste/Gap/FlightTests.lean#L53), [local constancy](../SquarePacking/WastedSpace/SharpWaste/Gap/CleanBits.lean#L74), [error on disjoint steps](../SquarePacking/WastedSpace/SharpWaste/Gap/RawHistory.lean#L30), [measured grid](../SquarePacking/WastedSpace/SharpWaste/Gap/BandHistory.lean#L52), [first-leaf coordinates](../SquarePacking/WastedSpace/SharpWaste/Gap/BlockWidths.lean#L23), [running unions](../SquarePacking/WastedSpace/SharpWaste/Gap/ExpansionBudget.lean#L30) and [choice of scales on a packing](../SquarePacking/WastedSpace/SharpWaste/Gap/HistoryRuns.lean#L55). |
| [How does the phase change?](orientations.md#high-intervals) | [Signed angle and low contribution](../SquarePacking/WastedSpace/SharpWaste/Gap/PhaseBand.lean#L51), [phase along a family of paths](../SquarePacking/WastedSpace/SharpWaste/Gap/FlightFamily.lean#L48) and [running unions](../SquarePacking/WastedSpace/SharpWaste/Gap/MeshTurns.lean#L60) | [Error on the board](../SquarePacking/WastedSpace/SharpWaste/Gap/SourceArea.lean#L80), [derivative between moving endpoints](../SquarePacking/WastedSpace/SharpWaste/Gap/PhysicalTurns.lean#L74), [mean variation](../SquarePacking/WastedSpace/SharpWaste/Gap/TurnBudget.lean#L28), [low drift](../SquarePacking/WastedSpace/SharpWaste/Gap/WindowDrift.lean#L47) and [drift across gaps](../SquarePacking/WastedSpace/SharpWaste/Gap/MissingDrift.lean#L45). |
| [Comparing two points in a moving window](orientations.md#high-intervals) | [Initial bound](../SquarePacking/WastedSpace/SharpWaste/Gap/ClippedSection.lean#L86), [one transition](../SquarePacking/WastedSpace/SharpWaste/Gap/ClippedStep.lean#L34) and [summed transport costs](../SquarePacking/WastedSpace/SharpWaste/Gap/AnchorFees.lean#L47) | [Independent offsets](../SquarePacking/WastedSpace/SharpWaste/Gap/OffsetLaw.lean#L66), [change of the mean](../SquarePacking/WastedSpace/SharpWaste/Gap/PairMotion.lean#L60), [phase prediction error](../SquarePacking/WastedSpace/SharpWaste/Gap/PairResidual.lean#L94) and [distortion](../SquarePacking/WastedSpace/SharpWaste/Gap/CarryDistortion.lean#L77). |
| [Missing observations](orientations.md#high-intervals) | [Phase tests on the same mesh](../SquarePacking/WastedSpace/SharpWaste/Gap/PhaseSample.lean#L29) | [Total height](../SquarePacking/WastedSpace/SharpWaste/Gap/MissingHeight.lean#L36), [entering widths](../SquarePacking/WastedSpace/SharpWaste/Gap/MissingLabels.lean#L50), [thin strips](../SquarePacking/WastedSpace/SharpWaste/Gap/ThinSamples.lean#L35), [variation on the strips](../SquarePacking/WastedSpace/SharpWaste/Gap/MissingVariation.lean#L40) and [total width discarded at off endpoints](../SquarePacking/WastedSpace/SharpWaste/Gap/MaskWidth.lean#L49). |
| [Transport across several observations](orientations.md#high-intervals) | [Cancellation along the mesh](../SquarePacking/WastedSpace/SharpWaste/Gap/PhysicalBalance.lean#L48) and [size of the transport error](../SquarePacking/WastedSpace/SharpWaste/Gap/TransportScale.lean#L22) | [Phase errors in boxes](../SquarePacking/WastedSpace/SharpWaste/Gap/PhaseBoxes.lean#L24), [covering the paths](../SquarePacking/WastedSpace/SharpWaste/Gap/CoveredPhase.lean#L38), [distortion on a section](../SquarePacking/WastedSpace/SharpWaste/Gap/SectionStretch.lean#L67) and [summed distortion](../SquarePacking/WastedSpace/SharpWaste/Gap/MeshStretch.lean#L88). |
| [Variation on surviving and returning windows](orientations.md#high-intervals) | [Combined bound on ordinary blocks](../SquarePacking/WastedSpace/SharpWaste/Gap/OrdinaryPrice.lean#L138) and [choice of scales](../SquarePacking/WastedSpace/SharpWaste/Gap/OrdinaryPrice.lean#L188) | [Two endpoints per interval](../SquarePacking/WastedSpace/SharpWaste/Gap/ResetWindow.lean#L53), [travel times](../SquarePacking/WastedSpace/SharpWaste/Gap/WindowClock.lean#L113), [the final section](../SquarePacking/WastedSpace/SharpWaste/Gap/Survivors.lean#L140), [partition of the windows](../SquarePacking/WastedSpace/SharpWaste/Gap/OrdinaryWindow.lean#L60), [low drift](../SquarePacking/WastedSpace/SharpWaste/Gap/OrdinaryDrift.lean#L103) and [the final part of a regular expansion](../SquarePacking/WastedSpace/SharpWaste/Gap/Front.lean#L34). |
| [Which initial readings enter the balance?](orientations.md#high-intervals) | [Clipped sum over whole blocks](../SquarePacking/WastedSpace/SharpWaste/Gap/SweptBalance.lean#L51) conditional on the sampled mesh estimates | [Count each gap once](../SquarePacking/WastedSpace/SharpWaste/Gap/CoarseChain.lean#L125), [cover arriving windows](../SquarePacking/WastedSpace/SharpWaste/Gap/ArrivalCover.lean#L50), [bound missed width](../SquarePacking/WastedSpace/SharpWaste/Gap/ArrivalBudget.lean#L129), [sum the variation across gaps](../SquarePacking/WastedSpace/SharpWaste/Gap/GapWindows.lean#L40) and [isolate the initial readings](../SquarePacking/WastedSpace/SharpWaste/Gap/ReturnBudget.lean#L38). |
| [Windows at the walls and cut](orientations.md#high-intervals) | [Balance on the measured mesh](../SquarePacking/WastedSpace/SharpWaste/Gap/GridBalance.lean#L48) and [path containment](../SquarePacking/WastedSpace/SharpWaste/Gap/GridSpan.lean#L136) | [Separation](../SquarePacking/WastedSpace/SharpWaste/Gap/GridSpacing.lean#L27), [box construction](../SquarePacking/WastedSpace/SharpWaste/Gap/GridCover.lean#L43), [overlap](../SquarePacking/WastedSpace/SharpWaste/Gap/GridOverlap.lean#L76), [scale choice](../SquarePacking/WastedSpace/SharpWaste/Gap/GridReady.lean#L43), [paths on the mesh](../SquarePacking/WastedSpace/SharpWaste/Gap/GridPaths.lean#L52) and [width lost to trimming](../SquarePacking/WastedSpace/SharpWaste/Gap/GridTrim.lean#L72). |
| [Local waste](orientations.md#local-waste) | [All four profiles and projected low variation](../SquarePacking/WastedSpace/SharpWaste/Gap/LocalWaste.lean#L68) | [Retained charge](../SquarePacking/WastedSpace/SharpWaste/Gap/ReservedCharge.lean#L28), [common choice of windows](../SquarePacking/WastedSpace/SharpWaste/Gap/FamilyPrice.lean#L57), [mass on each region](../SquarePacking/WastedSpace/SharpWaste/Gap/CommonReserve.lean#L53), [small-error estimate](../SquarePacking/WastedSpace/SharpWaste/Gap/SmallWaste.lean#L53) and [observations in physical coordinates](../SquarePacking/WastedSpace/SharpWaste/Gap/Observation.lean#L59). |
| [How much does the low slope change in a band?](orientations.md#low-tilt-bands) | [Uniform estimate in both directions](../SquarePacking/WastedSpace/SharpWaste/Gap/WholeBand.lean#L22) | [One normal at a time](../SquarePacking/WastedSpace/SharpWaste/Gap/NormalCost.lean#L64), [stopping before a zero region](../SquarePacking/WastedSpace/SharpWaste/Gap/ZeroPath.lean#L63), [finite bound](../SquarePacking/WastedSpace/SharpWaste/Gap/LowBand.lean#L63) and [choice of tolerances](../SquarePacking/WastedSpace/SharpWaste/Gap/BandTolerance.lean#L54). |
| [What if all three slopes are included?](orientations.md#full-slope-strips) | [Thin unions on the outward span](../SquarePacking/WastedSpace/SharpWaste/Gap/StripRuns.lean#L48) | [Projection](../SquarePacking/WastedSpace/SharpWaste/Gap/StripProjection.lean#L29), [long variation](../SquarePacking/WastedSpace/SharpWaste/Gap/StripLong.lean#L35), [restricted return test](../SquarePacking/WastedSpace/SharpWaste/Gap/RestartBand.lean#L62), [boundary cost](../SquarePacking/WastedSpace/SharpWaste/Gap/BufferMass.lean#L44) and [uniform tolerance](../SquarePacking/WastedSpace/SharpWaste/Gap/StripTolerance.lean#L36). |
| [What do clean edges imply?](orientations.md#clean-rectangles) | [Clean rectangle estimate](../SquarePacking/WastedSpace/SharpWaste/Gap/CleanRectangle.lean#L24) | [Edge holes](../SquarePacking/WastedSpace/SharpWaste/Gap/EdgeHoles.lean#L26), [column phases](../SquarePacking/WastedSpace/SharpWaste/Gap/ColumnPhase.lean#L55), [area cost](../SquarePacking/WastedSpace/SharpWaste/Gap/ColumnArea.lean#L47), [independent samples](../SquarePacking/WastedSpace/SharpWaste/Gap/FrameAverage.lean#L55) and [half-period test](../SquarePacking/WastedSpace/SharpWaste/Gap/HalfPeriod.lean#L47). |
| [How does the phase reach a curved end?](orientations.md#clean-rectangles) | [Rectangle family](../SquarePacking/WastedSpace/SharpWaste/Gap/PatchFamily.lean#L46) and [summed trace](../SquarePacking/WastedSpace/SharpWaste/Gap/ReturnBoxes.lean#L21) | [Shared rows](../SquarePacking/WastedSpace/SharpWaste/Gap/FrameRows.lean#L60), [low-tile count](../SquarePacking/WastedSpace/SharpWaste/Gap/FrameCount.lean#L58), [horizontal comparison](../SquarePacking/WastedSpace/SharpWaste/Gap/FlatShift.lean#L80), [starting sections](../SquarePacking/WastedSpace/SharpWaste/Gap/ReturnSections.lean#L19) and [crossing Jacobian](../SquarePacking/WastedSpace/SharpWaste/Gap/ReturnFlux.lean#L22). |
| [Comparing phases on a curved end](orientations.md#clean-rectangles) | [Mean pair distance on a family of windows](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceCover.lean#L26) | [Horizontal cancellation](../SquarePacking/WastedSpace/SharpWaste/Gap/LeafTrace.lean#L25), [remaining slope error](../SquarePacking/WastedSpace/SharpWaste/Gap/LeafTrace.lean#L42), [a single section](../SquarePacking/WastedSpace/SharpWaste/Gap/LeafTrace.lean#L81) and [the cost of covered returns](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceBudget.lean#L58). |
| [Return readings on the sampled grid](orientations.md#high-intervals) | [Clipped sum at gap starts and resets with an observed predecessor](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceReturns.lean#L43) | [Cell widths](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceWidth.lean#L77), [overlap](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceOverlap.lean#L24), [physical history error](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceHistory.lean#L121), [backward inclusion](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceGains.lean#L117), [extra margins](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceAllowance.lean#L60), [high area](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceHigh.lean#L37) and [fitted phases](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceLock.lean#L48). |
| [Horizontal flatness on return rectangles](orientations.md#clean-rectangles) | [Area of the exceptional paths](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceFlat.lean#L38) | [Choose omitted labels](../SquarePacking/WastedSpace/SharpWaste/Gap/FlatLabels.lean#L59) before the grid, [locate each path at the sampling column](../SquarePacking/WastedSpace/SharpWaste/Gap/FlatSections.lean#L36) and [integrate the exceptional width](../SquarePacking/WastedSpace/SharpWaste/Gap/FlatArea.lean#L36) on each tube. |
| [Local waste on return rectangles](orientations.md#local-waste) | [Joint choice of labels and tolerances](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceChoice.lean#L27) | [Retest the same profiles](../SquarePacking/WastedSpace/SharpWaste/Gap/ClockRetest.lean#L45), [combine the path tests](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceLabels.lean#L44), [bound the deviations](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceDeviation.lean#L48) on [enlarged patches](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceRegion.lean#L33) and [apply the waste estimate](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceWaste.lean#L47) with [compatible scales](../SquarePacking/WastedSpace/SharpWaste/Gap/WasteChoice.lean#L52). |
| [Newly high windows at advancing ends](orientations.md#high-intervals) | [Cubic estimate in final coordinates](../SquarePacking/WastedSpace/SharpWaste/Gap/EndTraces.lean#L72) | [Bound new width](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceGains.lean#L71), [charge all terminal segments once](../SquarePacking/WastedSpace/SharpWaste/Gap/TraceAllowance.lean#L92), [select the columns](../SquarePacking/WastedSpace/SharpWaste/Gap/EndWindows.lean#L57), [estimate full pair means](../SquarePacking/WastedSpace/SharpWaste/Gap/SampledTraces.lean#L42) and [restore the margins](../SquarePacking/WastedSpace/SharpWaste/Gap/EndTraces.lean#L39). |
| [Terminal predictions in the original windows](orientations.md#high-intervals) | [Bound in terms of the error in high turns](../SquarePacking/WastedSpace/SharpWaste/Gap/EndPrediction.lean#L65) | [Match the starting positions](../SquarePacking/WastedSpace/SharpWaste/Gap/EndPrediction.lean#L37), [change density and offsets](../SquarePacking/WastedSpace/SharpWaste/Gap/EndPullback.lean#L38), [separate the high turns](../SquarePacking/WastedSpace/SharpWaste/Gap/EndModel.lean#L27), [sum across blocks](../SquarePacking/WastedSpace/SharpWaste/Gap/EndTransport.lean#L39) and [bound the low-angle variation](../SquarePacking/WastedSpace/SharpWaste/Gap/OrdinaryPrice.lean#L95). |
| [Which windows see growth?](orientations.md#high-intervals) | [New width before exclusions](../SquarePacking/WastedSpace/SharpWaste/Gap/MeshDelay.lean#L36) and [delay on opposite quarters](../SquarePacking/WastedSpace/SharpWaste/Gap/MeshDelay.lean#L66) | [Step errors](../SquarePacking/WastedSpace/SharpWaste/Gap/FrontSpeed.lean#L42) control [net growth](../SquarePacking/WastedSpace/SharpWaste/Gap/FrontGrowth.lean#L119) and [speed](../SquarePacking/WastedSpace/SharpWaste/Gap/FrontSpeed.lean#L106). A [surviving point](../SquarePacking/WastedSpace/SharpWaste/Gap/FrontDelay.lean#L54) suffices for both edges. |
| [First-entry prediction](orientations.md#high-intervals) | [Upper bound on total tested width](../SquarePacking/WastedSpace/SharpWaste/Gap/TestedWidth.lean#L56) | [The running union](../SquarePacking/WastedSpace/SharpWaste/Gap/VisitTurns.lean#L34) gives a [cubic error bound](../SquarePacking/WastedSpace/SharpWaste/Gap/EntryPrice.lean#L38). Apply [phase separation](../SquarePacking/WastedSpace/SharpWaste/Gap/EntryDelay.lean#L77) and [clipping](../SquarePacking/WastedSpace/SharpWaste/Gap/DirectWidth.lean#L52) directly on the original windows. |
| [Resets after gaps and the swept integral](orientations.md#high-intervals) | [Cubic bound for the whole mesh](../SquarePacking/WastedSpace/SharpWaste/Gap/SampledSwept.lean#L39) under the common sampling bounds | [Pair each gap with its next block](../SquarePacking/WastedSpace/SharpWaste/Gap/AcrossWidth.lean#L115), [bound new width](../SquarePacking/WastedSpace/SharpWaste/Gap/AcrossGains.lean#L55) and [phase variation](../SquarePacking/WastedSpace/SharpWaste/Gap/AcrossDrift.lean#L54), then [transport the readings](../SquarePacking/WastedSpace/SharpWaste/Gap/AcrossReturns.lean#L36) and [sum the three families](../SquarePacking/WastedSpace/SharpWaste/Gap/SweptTotal.lean#L36). |
| [How many windows survive?](orientations.md#high-intervals) | [Lower bound after exclusions](../SquarePacking/WastedSpace/SharpWaste/Gap/TestTotal.lean#L103) and [finite contradiction](../SquarePacking/WastedSpace/SharpWaste/Gap/MeshConflict.lean#L40) | [Count regular blocks](../SquarePacking/WastedSpace/SharpWaste/Gap/RegularBlocks.lean#L53), [pull back the final exclusions](../SquarePacking/WastedSpace/SharpWaste/Gap/FinalExclusions.lean#L51), [select measurable starts](../SquarePacking/WastedSpace/SharpWaste/Gap/TestStarts.lean#L53) and [sum the losses](../SquarePacking/WastedSpace/SharpWaste/Gap/TestTotal.lean#L35). |
| [Why do three orientations fall short?](orientations.md#three-orientation-gap) | [Strict gap](../SquarePacking/WastedSpace/SharpWaste/Gap/Strict.lean#L143) and [relative comparison](../SquarePacking/WastedSpace/SharpWaste/Gap/Strict.lean#L156) | [Fix a block length](../SquarePacking/WastedSpace/SharpWaste/Gap/ClosingScale.lean#L23), [control large boards](../SquarePacking/WastedSpace/SharpWaste/Gap/ClosingBoard.lean#L24) and [exclude sharp sequences](../SquarePacking/WastedSpace/SharpWaste/Gap/Strict.lean#L29). |
| [How many tiles does a fourth orientation add?](orientations.md#three-orientation-gap) | [Count gain](../SquarePacking/WastedSpace/SharpWaste/Gap/Strict.lean#L147) and [outside any triple](../SquarePacking/WastedSpace/SharpWaste/Gap/Strict.lean#L151) | [Subtract the two wastes](../SquarePacking/WastedSpace/SharpWaste/Gap/Counts.lean#L38), [delete outside tiles](../SquarePacking/WastedSpace/SharpWaste/Gap/Counts.lean#L76) or [bound each orientation](../SquarePacking/WastedSpace/SharpWaste/Gap/Counts.lean#L108). |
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

## Covering measures

The [definitions](../SquarePacking/Covering/Basic.lean) use the open board and closed test tiles. The set of allowed orientations in `duality` can be infinite. For the list theorems, `withUpright` adjoins zero to a finite set of tilts.

```lean
import SquarePacking.Covering
open SquarePacking.Covering

#check duality
#check minimum_cover
#check saving_le_deficiency
#check finite_list
#check list_size_lower
#check fixed_list
#check Cut.four_corners
#check period_identity
#check Wall.profile
#check Wall.at_depth
#check bounded_of_bands
#check rectangle_of_bands
#check fractional_of_bands
#check saving_ratio_of_bands
#check upright_budget
#check Sparse.zero_iff
#check Sparse.angles_mono
#check Sparse.angles_card
#check Sparse.angle_bound
#check Sparse.oscillation
#check Sparse.simultaneous
#check Sparse.fractional
#check Sparse.integer_order
#check Sparse.real_order
#check Sparse.localization
#check Sparse.persistent
#check Restricted.saving_le
#check Restricted.sharp_offset
#check Restricted.short_board
#check Restricted.offset_order
#check Directional.reduction
#check Directional.power_bound
```

| Question | Lean proof |
| --- | --- |
| [What is the fractional packing value?](covering-measures.md#the-dual-packing) | [Finite separation](../SquarePacking/Covering/Separation.lean), [compactness and duality](../SquarePacking/Covering/Duality.lean), [strict compression](../SquarePacking/Covering/Transfer.lean) |
| [How much mass does each tile receive?](covering-measures.md#a-cover-made-of-lines) | [Vertical sections](../SquarePacking/Covering/Sections.lean), [finite chord sum](../SquarePacking/Covering/Tent.lean), [grid measure](../SquarePacking/Covering/Lines.lean), [error and saving](../SquarePacking/Covering/Certificate.lean) |
| [When are no extra tilts needed?](covering-measures.md#when-upright-tests-suffice) | [Exact upright mass](../SquarePacking/Covering/Upright.lean#L40) and [the threshold for an empty tilt list](../SquarePacking/Covering/Sparse.lean#L100) |
| [Why must the list grow?](covering-measures.md#why-fewer-angles-fail) | [Simultaneous approximation](../SquarePacking/Covering/Approximation.lean) and [finite and asymptotic bounds](../SquarePacking/Covering/Obstruction.lean) |
| [How many tilts suffice?](covering-measures.md#a-nested-list-of-tilts) | [Dyadic levels](../SquarePacking/Covering/Sparse/Scales.lean), [nested lists, tilt range and count](../SquarePacking/Covering/Sparse/Angles.lean) |
| [How do finitely many steps control an interval?](covering-measures.md#a-nested-list-of-tilts) | [Digit expansion](../SquarePacking/Covering/Sparse/Mesh.lean), [two averaging windows](../SquarePacking/Covering/Sparse/Crossing.lean), [discrete circle estimate](../SquarePacking/Covering/Sparse/Discrepancy.lean#L42) |
| [What is the order of the shortest list?](covering-measures.md#how-many-angles-must-a-common-list-contain) | [Two scales per band](../SquarePacking/Covering/Sparse/Bands.lean), [simultaneous upper bound](../SquarePacking/Covering/Sparse/Bounded.lean#L72) and [matching order for integer and real sides](../SquarePacking/Covering/Sparse.lean#L83) given `Sparse.Estimates` |
| [Where must line mass lie?](covering-measures.md#where-the-line-mass-must-lie) | [Cuts on integer lines, decay and persistence](../SquarePacking/Covering/Sparse/Localization.lean) under `Sparse.Estimates` and `Sparse.LineEstimates` |
| [How does the allowed angle affect savings?](covering-measures.md#restricted-angles) | [Shorter steps](../SquarePacking/Covering/Circle.lean#L144), [two band estimates](../SquarePacking/Covering/Restricted/Bands.lean), [arc excess](../SquarePacking/Covering/Restricted/Arcs.lean#L105) and [upper bound](../SquarePacking/Covering/Restricted/Bounded.lean#L151) under `Restricted.Estimates` and `Restricted.ArcEstimates` |
| [Which examples force the two terms?](covering-measures.md#lines-and-thin-strips) | [Integer lines](../SquarePacking/Covering/Certificate.lean#L174), [strip cover](../SquarePacking/Covering/Restricted/Strips.lean#L139), [all offsets through one half](../SquarePacking/Covering/Restricted/Strips.lean#L214) and [failure on short boards](../SquarePacking/Covering/Restricted/Strips.lean#L231) |
| [When do selectors behave like points?](covering-measures.md#directional-selectors) | [Two normals and exceptional patches](../SquarePacking/Covering/Restricted/Geometry.lean), [unconditional reduction](../SquarePacking/Covering/Restricted/Selectors.lean#L98) and [consequence of the restricted upper bound](../SquarePacking/Covering/Restricted/Selectors.lean#L151) |
| [How much mass can a rectangle contain?](covering-measures.md#how-the-rectangle-bound-works) | [Interior excess from the complement](../SquarePacking/Covering/Rectangles.lean#L161) and [four corner grids with closed overlaps](../SquarePacking/Covering/Cuts.lean#L170) |
| [How do tilted tests control a cut?](covering-measures.md#how-the-rectangle-bound-works) | [Periodized chords](../SquarePacking/Covering/Period.lean#L112), [oscillation on the circle](../SquarePacking/Covering/Circle.lean#L164) and [closed arcs including atoms](../SquarePacking/Covering/Arcs.lean#L148) |
| [Why is the bound independent of side length?](covering-measures.md#bounded-savings) | [Summing the discrepancies](../SquarePacking/Covering/Bands.lean) and [absorbing the worst saving](../SquarePacking/Covering/Bounded.lean#L70), conditional on `BandEstimates` |
| [What happens at one wall?](covering-measures.md#a-profile-along-one-wall) | [The row identity](../SquarePacking/Covering/Wall.lean#L23), [greedy choice of steps](../SquarePacking/Covering/Wall.lean#L116) and [one-dimensional load and loss at any depth](../SquarePacking/Covering/Wall.lean#L245) |
| [How much of the deletion threshold can savings certify?](covering-measures.md#bounded-savings) | [The ratio tends to zero under any uniform bound](../SquarePacking/Covering/Comparison.lean#L21), in particular [under the weighted estimates](../SquarePacking/Covering/Comparison.lean#L36) |

The [weighted estimates](../SquarePacking/Covering/Bounded.lean#L31) are an explicit hypothesis of `bounded_of_bands` and `fractional_of_bands`. The [finite-list version](../SquarePacking/Covering/Sparse/Bounded.lean#L24) uses only the signed tilts in the specified set. The [verification guide](verification.md#covering-measures) identifies the steps proved in the manuscript.

<a name="checking-the-finite-square-results"></a>

## Finite square packings

[`Simple.lower`](../SquarePacking/Finite/Simple.lean#L100) computes the row and offset from $n\ge36$ and proves the [three-term formula](finite-square-packing.md#a-three-term-lower-bound) given the [packing inputs](../SquarePacking/Finite/Simple.lean#L52). [`Simple.remaining`](../SquarePacking/Finite/Simple/Flux.lean#L50) reduces the small offsets to one finite set. Independently, [`Simple.comparison`](../SquarePacking/Finite/Simple/Comparison.lean#L29) compares the formula to a supremum given two affine upper bounds on the saving. See the [verification guide](verification.md#three-term-bound) for the external checks.

The [finite square packing catalogue](finite-square-packing.md#results-by-count) links each tile count to the argument and its inputs. The [eight-deletion table](finite-square-packing.md#eight-deletions-from-a-square-grid) pairs each certificate with the Lean theorem for the whole interval. The [nine-deletion table](../verification/external/nine-deletions/README.md) gives the mass test and replay group at each side.

The [interpolation module](../SquarePacking/Finite/Interpolation.lean) treats the tile count as a parameter. `Board.linear` gives the affine formula, `Board.iterative` proves the bound after any finite number of steps and `Board.iterate_gain` proves strict improvement at each step. The [verification guide](verification.md#tapered-interpolation) explains the geometric hypotheses and the independent checks.

[`Board.area_interval`](../SquarePacking/Finite/Interpolation.lean#L82) takes a real correction $d$. Two inequalities at one trial give $n+d\le s(n)^2$ throughout the interval $\mathcal C(t)<n\le L^2-d$. The [finite check for five](../verification/external/interpolation/README.md#five-unit-bound) supplies the trial parameters and combines the intervals with deletion bounds.

[`FiveUnits.uniform`](../SquarePacking/Finite/FiveUnits.lean#L59) gives the capped correction for every $k\ge610$ from [normalized geometric estimates](../SquarePacking/Finite/FiveUnits/Rows.lean#L74) and three signed tests. [`FiveUnits.correction`](../SquarePacking/Finite/FiveUnits.lean#L90) includes the finite ranges using interpolation, deletion bounds and the [weighted perimeter tests](../SquarePacking/Finite/FiveUnits/Weights.lean). See the [verification guide](verification.md#five-units-above-the-area-bound) for the geometric and computational inputs.

[`GridIntervals.small`](../SquarePacking/Finite/GridIntervals.lean#L63) for $6\le k\le20$ and [`GridIntervals.large`](../SquarePacking/Finite/GridIntervals.lean#L87) for $k\ge610$ give [both grid endpoints](wasted-space.md#when-can-a-packing-beat-the-grid). In each proof, [`GridIntervals.optimal`](../SquarePacking/Finite/GridIntervals.lean#L49) uses the integer tile count to extend grid optimality through $x^2=k^2+6$.

[`Growth.area`](../SquarePacking/Finite/Growth.lean#L105) strengthens the five-unit correction using the [moving cuts](../SquarePacking/Finite/Growth/Rates.lean#L34) and [large-waste estimate](../SquarePacking/Finite/Growth/Tail.lean#L52). The [inversion](../SquarePacking/Finite/Growth.lean#L49) selects the denominator by an integer test. The [crossover at 1024](../SquarePacking/Finite/Growth.lean#L114) is unconditional. The side bound takes [geometric and numerical inputs](verification.md#a-growing-area-correction).

Given the [four additional Fourier estimates](../SquarePacking/Finite/Growth/Refinements.lean#L27), [`Growth.refined`](../SquarePacking/Finite/Growth/Refinements.lean#L59) justifies switching denominators using the grid size alone. [`Growth.deletions`](../SquarePacking/Finite/Growth/Refinements.lean#L88) applies the last coefficient at $k\ge3\cdot10^{24}$ to bound $c^\ast(k+1)$.

[`Board.correction_ceiling`](../SquarePacking/Finite/Interpolation/Ceiling.lean#L18) bounds the saving of any trial by the saving before contraction. The [affine rule](../SquarePacking/Finite/Interpolation/Ceiling.lean#L43) obeys the same bound. The [extension identity](../SquarePacking/Finite/Interpolation/Ceiling.lean#L58) reduces each profile comparison to its slope and one value.

Compare $s(433)=21$ with the full result $s(k^2-8)=k$ for $k\ge13$. The first theorem needs the mass and coverage of the same table. The second combines checks at sides 17–21 with [cited results](verification.md#eight-deletions) at 13–16 and from 22 onward.

```lean
import SquarePacking.Finite.EightDeletions
import SquarePacking.Finite.NineDeletions
import SquarePacking.Deficiency.Thresholds.Deletions
#check SquarePacking.Finite.minimumSide_433
#check SquarePacking.Finite.minimumSide_eight_deletions
#check SquarePacking.Finite.NineDeletions.Replay.exact
#check SquarePacking.Finite.minimumSide_nine_deletions_interval
#check SquarePacking.Deficiency.Thresholds.six_eq_six
#check SquarePacking.Deficiency.Thresholds.seven_le_ten
#check SquarePacking.Deficiency.Thresholds.eight_le_thirteen
#check SquarePacking.Deficiency.Thresholds.nine_ge_ten
#check SquarePacking.Deficiency.Thresholds.nine_le_seventeen
#check SquarePacking.Deficiency.Thresholds.ten_le_forty
```

<details>
<summary>Proof files for deletions and strip measures</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| Can six deletions suffice? | [SixDeletions](../SquarePacking/Finite/SixDeletions.lean) | [Closed-tile counting](../SquarePacking/Finite/StrictCover.lean), [uniform rectangle proof](../SquarePacking/Finite/SixDeletions/) and [seven cubic deletions](../SquarePacking/CubePacking/SevenDeletions.lean) |
| What happens after seven deletions at sides 7–14? | [SevenDeletions](../SquarePacking/Finite/SevenDeletions.lean) | [One-sided limits](../SquarePacking/Finite/SevenDeletions/Boundary.lean), [selector contacts](../SquarePacking/Finite/SevenDeletions/Contact.lean), [charges](../SquarePacking/Finite/SevenDeletions/Charge.lean), [rotation after enlargement](../SquarePacking/Finite/SevenDeletions/Tilt.lean) and [neighbor compensation](../SquarePacking/Finite/SevenDeletions/Compensation.lean) |
| Can eight deletions save space for $k\ge13$? | [EightDeletions](../SquarePacking/Finite/EightDeletions.lean#L190) | [Selectors and points at 17–18](../SquarePacking/Finite/EightDeletions/Selectors.lean#L106), [integrated counting](../SquarePacking/Finite/EightDeletions/Selectors.lean#L137), [cell and segment charges at 19–21](../SquarePacking/Finite/EightDeletions.lean#L63), [disjoint counting](../SquarePacking/Finite/EightDeletions.lean#L99), [external inputs](verification.md#eight-deletions). |
| Can nine deletions save space for $k\ge17$? | [NineDeletions](../SquarePacking/Finite/NineDeletions.lean#L91) | [Point charges](../SquarePacking/Finite/NineDeletions/Selectors.lean#L44), [transfers from side 25](../SquarePacking/Finite/NineDeletions/Transfer.lean#L60), [corner reuse](../SquarePacking/Finite/NineDeletions/Transfer.lean#L71) and [replay inputs](verification.md#nine-deletions). |
| Which thresholds depend on reported equalities? | [Thresholds.Deletions](../SquarePacking/Deficiency/Thresholds/Deletions.lean) | [The finite reports](grid-deficiency.md#reported-equalities), [ranges](grid-deficiency.md#guarantees-for-larger-grids) and strict packings are explicit hypotheses. |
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

For a staircase, a standard strip or a longer strip, including upright extensions, the first conclusion of `Family.cutoffs` gives a strictly smaller packing above 586 tiles. `CutoffChecks` supplies the [finite comparisons](verification.md#smaller-göbel-packings) below integer part 100.

```lean
import SquarePacking.Finite.Goebel.Cutoffs
open SquarePacking

example {L : ℝ} {n : ℕ} (family : Goebel.Family L n)
    (checks : Goebel.CutoffChecks) (more : 586 < n) : minimumSide n < L :=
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
| When is the excess side less than half a unit? | [From 10,000](../SquarePacking/Finite/Goebel/Upper.lean#L90) and [from 1,948](../SquarePacking/Finite/Goebel/HalfUnit.lean#L31) | The latter uses [150 rational layouts](../verification/external/goebel/half-unit/README.md) for its finite input. |

The local Göbel proof uses only the geometric hypotheses on the selected tiles.

</details>

## Rectangle packing

For [rectangle deficiency](#rectangle-deficiency), either side may stay fixed. For [two-sided waste](wasted-space.md#two-sided-rectangle-waste), `strictRectPackingNumber a b` counts tiles in a rectangle with both sides strictly smaller. The [width estimate](../SquarePacking/WastedSpace/TwoSided.lean#L65) allows the height to stay fixed. Applying it in both directions gives the quantitative bound for all positive sides. Only the last two results below require sufficiently large sides.

```lean
import SquarePacking.WastedSpace.TwoSided
open SquarePacking SquarePacking.WastedSpace

#check strictRectPackingNumber_attained
#check packingNumber_le_strictRect
#check two_sided_rectangle_waste
#check strict_rectangle_small_defect
#check strict_rectangle_arbitrary_multiple
#check strict_rectangle_sum
```

Two tiles in a rectangle of width $1\le W<2$ need height at least two. Here `.mp` selects the necessary condition from `two_iff`, and `⟨P⟩` supplies the packing. `LocalBounds` collects the [three one-tile inequalities](../verification/external/narrow/README.md).

```lean
import SquarePacking.Finite.Narrow
open SquarePacking

example (h : Narrow.LocalBounds) {W H : ℝ} (lo : 1 ≤ W) (hi : W < 2)
    (P : Packing (Fin 2) W H) : 2 ≤ H :=
  (Narrow.two_iff h lo hi).mp ⟨P⟩
```

The [narrow rectangle theorem](../SquarePacking/Finite/Narrow.lean) combines [separating slopes](../SquarePacking/Finite/Narrow/Walk.lean), [total variation](../SquarePacking/Finite/Narrow/Variation.lean) and [parity](../SquarePacking/Finite/Narrow/Parity.lean). See also the [unique minimizing slope](../SquarePacking/Finite/Narrow/Minimum.lean) and the [matching packings](../SquarePacking/Finite/Narrow/Construction.lean).

## Square covering

The two [covering papers](../papers/README.md#square-covering) start with the geometric covering problem. The [weighted covering measures](#covering-measures) used for packing bounds have a separate library.

| Where to read the argument | Where to start in Lean |
| --- | --- |
| [Profile paper, Theorems 1–2](../papers/covering-a-square-with-unit-squares.pdf) | [Profile](../SquarePacking/SquareCovering/Profile/Order.lean) · [Strict enlargement and half-integers](../SquarePacking/SquareCovering/Order.lean) · [Exact reset](../SquarePacking/SquareCovering/Construction/Reset.lean) |
| [Profile paper, §§7–14](../papers/covering-a-square-with-unit-squares.pdf#page=8) | [Wall transport guide](square-covering-transport.md) · [One-sided inequality](../SquarePacking/SquareCovering/Profile/Gap.lean) |
| [Sharp paper, §§1–7](../papers/the-leading-cost-of-covering-a-square.pdf#page=2) | [Straight sections](../SquarePacking/SquareCovering/Sharp/Straight.lean) · [Choice of direction](../SquarePacking/SquareCovering/Sharp/CheapDirection.lean) · [Lower coefficient](../SquarePacking/SquareCovering/Sharp/ProfileLower.lean) |
| [Sharp paper, Appendix C](../papers/the-leading-cost-of-covering-a-square.pdf#page=32) | [Construction](../SquarePacking/SquareCovering/Sharp/Upper.lean) · [Both limits](../SquarePacking/SquareCovering/Sharp/Limits.lean) |
| [Sharp paper, §§8–9](../papers/the-leading-cost-of-covering-a-square.pdf#page=19) | [Moving fractions](../SquarePacking/SquareCovering/SharpComparison.lean) · [Grid thresholds](../SquarePacking/SquareCovering/GridThresholds.lean) · [Inverse law](../SquarePacking/SquareCovering/Inverse/Additive.lean) · [Deletions](../SquarePacking/SquareCovering/Inverse/Deletions.lean) |

For [covers by unit squares](square-covering.md), `extra b k` is the fewest tiles beyond $k^2$ needed to cover a square of some side strictly larger than $k$. The orientation budget `b` can be `⊤` for unrestricted covers or `3` for up to three orientations.

```lean
import SquarePacking.SquareCovering.Order
open SquarePacking.SquareCovering

#check three_orientation_upper
#check excess_away_from_next_integer
#check extra_theta
#check extra_not_sqrt
#check half_integer
#check side_stable
```

The [construction for strict enlargement](../SquarePacking/SquareCovering/Construction/UpperBound.lean) uses three orientations. The [lower bound](../SquarePacking/SquareCovering/Rigidity/TransportBound.lean) holds for every positive budget.

For the [full profile](square-covering.md#approaching-an-integer-from-below), `profile L` evaluates `envelope L δ` at the gap to the next integer. The [upper bound](../SquarePacking/SquareCovering/Profile/Envelope.lean) allows unrestricted orientations. The [one-sided inequality](../SquarePacking/SquareCovering/Profile/Gap.lean) holds for every positive budget.

```lean
import SquarePacking.SquareCovering.Profile.Order
open SquarePacking.SquareCovering

#check profile_theta
#check profile_upper
#check excess_gap
#check profile_lower
#check Profile.first
#check Profile.middle
#check Profile.last
#check Profile.transitions
#check grid_order
#check profile_integer
```

For the [sharp coefficient](square-covering.md#sharp-coefficient), write $\Delta=\lceil L\rceil-L$. The three statements concern the unrestricted minimum tile count.

* `sharp_lower` gives coefficient $K-\epsilon$ for every sufficiently large side with $\Delta L^{3/7}\ge1$.
* `sharp_relative` gives the limit $K=20/3^{3/5}$ when both $L$ and $\Delta L^{3/7}$ tend to infinity.
* `sharp_additive` gives the error $o(L^{3/5})$ over all real sides, including integers.

```lean
import SquarePacking.SquareCovering.Sharp.Limits
open SquarePacking.SquareCovering

#check sharp_lower
#check sharp_relative
#check sharp_additive
#check Sharp.minimum
#check sharp_upper
#check sharp_upper_relative
```

To check one direction on its own, [Sharp.Upper](../SquarePacking/SquareCovering/Sharp/Upper.lean) gives the construction for $L\ge1$ and its relative estimate. [Sharp.ProfileLower](../SquarePacking/SquareCovering/Sharp/ProfileLower.lean) gives the last-range lower bound with the profile as normalization.

For the [comparison with packing](square-covering.md#covering-excess-and-packing-waste), `fraction_comparison` allows $r_k\to r$ for any $0<r<1$. The example specializes it to a fixed fraction. For $0<r_k<1$ with $(1-r_k)k^{3/7}\to\infty$, `relative_comparison` takes the minimum of grid waste and covering excess.

```lean
import SquarePacking.SquareCovering.SharpComparison
open SquarePacking SquarePacking.SquareCovering Filter Asymptotics

example {r : ℝ} (pr : 0 < r) (hr : r < 1) :
    (fun k : ℕ => excess ⊤ (k + r)) ~[atTop] (fun k : ℕ => minimumWaste (k + r)) :=
  (fraction_comparison ⟨pr, hr⟩ tendsto_const_nhds).1

#check moving_fraction_excess_limit
#check fraction_excess_relative
#check fraction_comparison
#check half_integer_asymptotics
#check relative_comparison
#check inverse_square_waste
#check inverse_square_contrast
```

For [strict enlargement](square-covering.md#why-a-tiny-increase-matters), the coefficient of the jump in tile count follows from the covering limits alone.

```lean
import SquarePacking.SquareCovering.Sharp.Enlargement
open SquarePacking.SquareCovering

#check extra_limit
#check extra_asymptotic
```

The [comparison with the first extra square](adding-squares.md#extra-packing-area-and-extra-covering-tiles) uses the packing limit as well. The example combines the three equivalences in `grid_thresholds`. The last theorem allows any eventually positive $m=o(k^{3/5})$ extra packed tiles.

```lean
import SquarePacking.SquareCovering.GridThresholds
open SquarePacking SquarePacking.SquareCovering Filter Asymptotics

example : extra ⊤ ~[atTop] (fun k : ℕ => minimumSide (k ^ 2 + 1) ^ 2 - (k : ℝ) ^ 2) := by
  obtain ⟨count, strips, area⟩ := grid_thresholds
  exact (count.trans strips).trans area

#check extra_equivalent_area
```

For the [largest side with a given tile count](square-covering.md#largest-side-for-a-fixed-count), `sideCorrection` is the predicted shortfall from $\sqrt n$. The additive result includes squares. The ratio in `side_relative_limit` uses the nonsquare hypothesis so that the denominator is positive.

```lean
import SquarePacking.SquareCovering.Inverse.Additive
open SquarePacking.SquareCovering

#check sideCorrection
#check side_additive
#check side_relative
#check side_relative_limit
```

The [estimates below a square count](square-covering.md#below-a-square-count) can be checked independently of the sharp coefficient. For $n=k^2-m$, `deletion_bounds` compares $n-S(n)^2$ with `deletionScale k m` when $k^{3/8}\le m\le k$. For smaller deletions, check the bounds on $k-S(n)$.

```lean
import SquarePacking.SquareCovering.Inverse.Deletions
open SquarePacking.SquareCovering

#check deletionScale
#check deletion_bounds
#check few_deletions
#check one_deletion
```

For [tilt on straight sections](square-covering.md#tilt-on-straight-sections), `Sharp.SectionBound.read` specializes the estimate to an actual tile choice. The local version allows an angular error bounded by a fixed multiple of the excess in a disk. `Sharp.edge_mass` sums this local excess along the edges of the completed cover. `Sharp.active_comparison` proves the slope estimate needed for the flux bound, including points on tile boundaries.

```lean
import SquarePacking.SquareCovering.Sharp.Transport
open SquarePacking.SquareCovering

#check optimal_straight_energy
#check Sharp.exists_reading
#check Sharp.SectionBound.read
#check Sharp.straight_energy
#check Sharp.local_straight_energy
#check Sharp.completed_count
#check Sharp.completed_density
#check Sharp.edge_mass
#check Sharp.completed_phase_error
#check Sharp.active_comparison
#check Sharp.active_flux
#check Sharp.smooth_straight_energy
#check Sharp.transport
```

For [small tilts and the two phase ratios](square-covering.md#which-tilts-carry-the-energy), `Sharp.low_energy` and `Sharp.optimal_ratio` apply throughout the last profile range, including the transition. The latter uses $x=(L/\Delta)^{1/120}$, so the tilt scale is $d=x^{-48}$ and the height scale is $L\sqrt d$. The proof first controls a unit phase on boxes and then returns to the full sum on both translates of a straight column.

```lean
import SquarePacking.SquareCovering.Sharp.FullTrace
import SquarePacking.SquareCovering.Sharp.LowEnergy
import SquarePacking.SquareCovering.Sharp.OptimalRatio
open SquarePacking.SquareCovering

#check Sharp.affine_model
#check Sharp.full_trace
#check Sharp.normalized_trace_cost
#check Sharp.tilt_band
#check Sharp.smooth_moments
#check Sharp.low_energy
#check Sharp.optimal_ratio
```

For [two moving rows](square-covering.md#comparing-two-moving-rows), `Sharp.covering_pairs` assumes flatness and bounds on both endpoint distributions. `Sharp.sampled_pairs` proves those inputs for paths starting at a common column with a signed shift. Its scale is $e=x^{-24}$ and the shift may have magnitude up to $x^{48}$. The window estimates use the same flow in either direction.

For the [two-span estimate](square-covering.md#one-column-for-both-spans), `Sharp.one_column` allows a further exclusion of heights after the column is chosen. `Sharp.span_launch` gives its required size and supplies both pairs of paths. `Sharp.short_account` builds the vertical variation measure for selected profiles. `Sharp.two_spans` gives the retained energy and the first-moment bound with separate directional costs.

```lean
import SquarePacking.SquareCovering.Sharp.SpanLaunch
import SquarePacking.SquareCovering.Sharp.TwoSpans
open SquarePacking.SquareCovering

#check Sharp.covering_restart
#check Sharp.moving_window
#check Sharp.shared_slope
#check Sharp.long_covering_window
#check Sharp.covering_pairs
#check Sharp.good_paths
#check Sharp.sample_marginal
#check Sharp.regular_rows
#check Sharp.sampled_pairs
#check Sharp.retained_grid
#check Sharp.select_short
#check Sharp.Selected.jump_cost
#check Sharp.two_approximations
#check Sharp.one_column
#check Sharp.span_launch
#check Sharp.short_account
#check Sharp.SpanSample.span_bound
#check Sharp.two_spans
```

For the [joint budget](square-covering.md#one-excess-budget-for-both-directions), `Sharp.common_overlap` sums the weighted variation of a finite family of windows. `Sharp.launch_axis` constructs profiles for either direction from fitted sections and explicit scalar tests. `Sharp.Selected.launch` uses the vertical anchors from the two-span comparison.

Given admissible profiles on both axes, `Sharp.six_costs` proves bounded variation and bounds the six costs for any measures satisfying `Sharp.VariationLaw`. Use `Sharp.AxisProfiles.Ready.law` to obtain such measures and `Sharp.sixFactor_le` to simplify the coefficient. The endpoint atoms use the width at the adjusted endpoints.

```lean
import SquarePacking.SquareCovering.Sharp.SelectedPayment
open SquarePacking.SquareCovering

#check Sharp.Isolated.exact_pair
#check Sharp.PrivateStrips.unused
#check Sharp.unused_jump
#check Sharp.common_overlap
#check Sharp.paymentTests
#check Sharp.anchor_payment
#check Sharp.launch_axis
#check Sharp.Selected.launch
#check Sharp.AxisProfiles.Ready.finite
#check Sharp.AxisProfiles.Ready.law
#check Sharp.six_costs
#check Sharp.sixFactor_le
```

[Sharp.cheap_direction](../SquarePacking/SquareCovering/Sharp/CheapDirection.lean) chooses the cheaper of the two orders on the same six costs. [Sharp.finite_lower](../SquarePacking/SquareCovering/Sharp/FiniteLower.lean) applies the two-span estimate in that order. The [scale choices](../SquarePacking/SquareCovering/Sharp/CoverScale.lean) and the [lower proof](../SquarePacking/SquareCovering/Sharp/ProfileLower.lean) discharge the geometric and numerical conditions.

Import [`SquarePacking.SquareCovering`](../SquarePacking/SquareCovering.lean) for all these results as well as `side_attained` and `half_integer_comparison`.

## Cube packing

The half-strip check transfers six planar deletions to seven cubic deletions. For seven through ten planar deletions it adds two. Opening `SquarePacking.CubePacking` makes `minimumSide` refer to cubes. Each planar hypothesis keeps its full name.

```lean
import SquarePacking.CubePacking.SixFace
open SquarePacking.CubePacking

example (h : SixFace.Replay .halfStrip) (planar : SquarePacking.minimumSide 75 = 9) :
    minimumSide 722 = 9 :=
  minimumSide_cube_sub_succ_of_planar (k := 9) (j := 6) h
    (by decide) (by decide) (by decide) planar

example (h : SixFace.Replay .halfStrip) (planar : SquarePacking.minimumSide 93 = 10) :
    minimumSide 991 = 10 :=
  minimumSide_interval_of_le_cStar (k := 10) (by decide)
    (nine_le_cStar_of_planar_seven h (by decide) planar) (by decide) (by decide)

example (h : SixFace.Replay .halfStrip) (planar : SquarePacking.minimumSide 161 = 13) :
    minimumSide 2187 = 13 :=
  minimumSide_cube_sub_ten_of_planar (k := 13) h (by decide) planar

example (h : SixFace.Replay .halfStrip) (planar : SquarePacking.minimumSide 280 = 17) :
    minimumSide 4902 = 17 :=
  minimumSide_interval_of_le_cStar (k := 17) (by decide)
    (eleven_le_cStar_of_planar_nine h (by decide) planar) (by decide) (by decide)

example (h : SixFace.Replay .halfStrip) (planar : SquarePacking.minimumSide 1590 = 40) :
    minimumSide 63988 = 40 :=
  minimumSide_interval_of_le_cStar (k := 40) (d := 12) (by decide)
    (le_cStar_of_planar h (j := 10) (by decide) (by decide) planar (by decide))
    (by decide) (by decide)
```

<details>
<summary>Proof files for finite counts, transfers and asymptotics</summary>

| Question | Start with | Proof ingredients |
| --- | --- | --- |
| Which cube counts force a given side? | [CubePacking.Finite](../SquarePacking/CubePacking/Finite.lean) | [Common geometry](../SquarePacking/CubePacking/Geometry/), [side-three estimates](../SquarePacking/CubePacking/SideThree/), [weighted planes](../SquarePacking/CubePacking/GridCover.lean) and [square-containing sections](../SquarePacking/CubePacking/SquareSections.lean). Each side-three count has its own [build target](verification.md#checking-a-side-three-result-on-its-own). |
| How do planar bounds transfer to cubes? | [CubePacking](../SquarePacking/CubePacking.lean) | [Two opposite faces and six faces](#following-the-two-cube-transfers) give independent bounds. |
| [When do nine to twelve deletions still force side $k$?](cubic-asymptotics.md#nine-through-twelve-deletions-from-a-cubic-grid) | [NineDeletions](../SquarePacking/CubePacking/NineDeletions.lean#L26) · [TenDeletions](../SquarePacking/CubePacking/TenDeletions.lean#L26) · [ElevenDeletions](../SquarePacking/CubePacking/ElevenDeletions.lean#L26) · [Twelve from the planar threshold](../verification/Signatures.lean#L9131-L9138) | The [half-strip bound](../SquarePacking/CubePacking/SixFace.lean#L98) and the [whole-interval deduction](../SquarePacking/CubePacking/SixFace.lean#L106) apply to each of the [four planar ranges](grid-deficiency.md#guarantees-for-larger-grids). |
| How many cubes force side three? | [Finite cube packings](../SquarePacking/CubePacking/Finite.lean) | The [16-cube proof](../SquarePacking/CubePacking/Sixteen.lean) uses shared side-three checks and [three groups of local inputs](../verification/external/sixteen/README.md#what-lean-proves). Each of the [earlier results](verification.md#checking-a-side-three-result-on-its-own) also has a separate import. |
| [How many cubic deletions are necessary?](cubic-asymptotics.md#a-lower-bound-from-the-planar-coefficient) | [DeletionLower](../SquarePacking/CubePacking/Asymptotics/DeletionLower.lean#L53) | The [one-plane inequality](../SquarePacking/CubePacking/SixFace.lean#L65) and the [planar lower limit](../SquarePacking/Deficiency/WallSequence.lean#L66) give every coefficient below $(39/28)C_\ast$ [eventually](../SquarePacking/CubePacking/Asymptotics/DeletionLower.lean#L24). |
| [How many deletions suffice to shrink a cubic grid?](cubic-asymptotics.md#the-shell-construction-and-strict-compression) | [DeletionUpper](../SquarePacking/CubePacking/Asymptotics/DeletionUpper.lean#L20) | [ShellBounds](../SquarePacking/CubePacking/Asymptotics/ShellBounds.lean) sums the [shell recurrence](../SquarePacking/CubePacking/Asymptotics/Shell.lean#L194). The [planar theorem](../SquarePacking/Deficiency/Asymptotics.lean#L33) gives exponent $11/8$ for cubes, and the [staircase proof](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L57) independently gives $7/5$. |
| What happens at large cubic side lengths? | [CubePacking.Asymptotics](../SquarePacking/CubePacking/Asymptotics.lean) | [Direct construction](../SquarePacking/CubePacking/CubicWaste.lean), [shells](../SquarePacking/CubePacking/Asymptotics/Shell.lean) and [analytic estimates](cubic-asymptotics.md#lean-verification-of-the-cubic-asymptotics). |

</details>

### Following the two cube transfers

Both arguments use the [geometry of plane sections](../SquarePacking/CubePacking/Sections/). They count different layers of a packing.

- **Two opposite faces.** [Dichotomy](../SquarePacking/CubePacking/Dichotomy.lean) gives a geometric alternative for one tile at a wall. [Transfer](../SquarePacking/CubePacking/Transfer.lean) turns it into a deletion bound. [WastedVolume](../SquarePacking/CubePacking/WastedVolume.lean) uses the same alternative at real side lengths.
- **Six faces.** [SixFace](../SquarePacking/CubePacking/SixFace.lean) combines the wall inequalities and [corner count](../SquarePacking/CubePacking/SixFace/Counting.lean). A [planar obstruction with $j\ge2$ deletions](../SquarePacking/CubePacking/SixFace.lean#L76) yields at least $j+1$ cubic deletions. The integer bound gives $j+2$ for [seven](../SquarePacking/CubePacking/SixFace.lean#L113), [eight](../SquarePacking/CubePacking/SixFace.lean#L119) and [nine](../SquarePacking/CubePacking/SixFace.lean#L125) planar deletions.

The half-strip proof also gives a [uniform factor of $7/6$](../SquarePacking/CubePacking/SixFace.lean#L138) and the [offset bound](../SquarePacking/CubePacking/SixFace.lean#L148) for $c_2^\ast(k)\ge2$. The lower limit uses the one-plane proof. The [verification guide](verification.md#finite-transfers-from-the-plane) separates their inputs.

These commands build the six-face proof and its asymptotic consequence and check both orientation covers.

```sh
lake build SquarePacking.CubePacking.SixFace
lake build SquarePacking.CubePacking.Asymptotics.DeletionLower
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

## Centered square averages

The [two-column example](../byproducts/hardy-littlewood/README.md) uses [Lin’s recursive theorem](../vendor/lin/CenteredMaximal/Recursive/Periodic.lean#L65). The normalization theorem applies to any checked integer period with positive mass below its area. The two numerical theorems take the single finite input `Certificate`.

```lean
import SquarePacking.HardyLittlewood
open SquarePacking.HardyLittlewood

#print Certificate
#check Period.normalized
#check square_lower
#check square_decimal
```

## Related problems

The [interval bounds](related-problems.md#twelve-steps-and-the-envelope) use the same two geometric hypotheses, `CornerTest` and `ChainTest`. Each bound takes one [finite layout](../verification/external/steps/README.md#finite-inputs) as a further input. For example, [`twenty_two`](../SquarePacking/Deficiency/Steps/Envelope.lean#L113) uses 510 tiles strictly below side 23 to prove $c^\ast(k+r)+3\le c^\ast(k)+r$ whenever $k\ge1$ and $r\ge22$.

```lean
import SquarePacking.Deficiency.Steps.Envelope
open SquarePacking.Deficiency.Steps

#check twelve
#check seventeen
#check twenty
#check twenty_two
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
