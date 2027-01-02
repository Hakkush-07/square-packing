# Papers and citations

Hakan Karakuş · [Square Packing](../README.md) · [Theorem overview](../docs/square-packing.md#theorems) · [Notation](../docs/notation.md#notation-in-the-papers) · [Mathematical references](../docs/references.md)

Each title opens a PDF. The result links lead to theorem statements, proof ideas and verification notes. For formal proofs, see the [Lean library](../docs/lean.md) and the [verification guide](../docs/verification.md). Download the [BibTeX file](citations.bib) to use the keys below.

**Contents**

[Wasted space and asymptotics](#wasted-space-and-asymptotics) · [Grid deficiency](#grid-deficiency) · [Orientations and tilt](#orientations-and-tilt) · [Finite packings and general bounds](#finite-packings-and-general-bounds)

[Constructions and classical packings](#constructions-and-classical-packings) · [Square covering](#square-covering) · [Higher-dimensional packing](#higher-dimensional-packing) · [Piercing and related problems](#piercing-and-related-problems) · [Citation notes](#citation-notes) · [Typesetting](#typesetting)

## Wasted space and asymptotics

How much area must a packing leave empty? At side $k+1/2$, the least waste is asymptotic to $\frac{10}{3}(6\sqrt{2})^{2/5}k^{3/5}$. The first paper treats every fixed fractional part. The second lets it vary with $k$ and finds the extra side length needed for [one more square](../docs/adding-squares.md#the-first-extra-square). Both papers link to their Lean proofs.

| Paper (PDF) | Results and proofs | Source and BibTeX key |
| --- | --- | --- |
| [Sharp waste at a fixed fractional part](sharp-waste-at-a-fixed-fractional-part.pdf) (working manuscript) | [Sharp waste coefficient](../docs/wasted-space.md#where-does-the-sharp-coefficient-come-from) and [the three-orientation gap](../docs/orientations.md#three-orientation-gap) | [LaTeX](sharp-waste-at-a-fixed-fractional-part.tex)<br>`karakus2026sharpwaste` |
| [The first extra square and the waste transition](the-first-extra-square-and-the-waste-transition.pdf) (working manuscript) | [First extra square](../docs/adding-squares.md#the-first-extra-square), [uniform waste](../docs/wasted-space.md#one-formula-across-the-row) and [inverse laws](../docs/adding-squares.md#one-formula-for-every-count) | [LaTeX](the-first-extra-square-and-the-waste-transition.tex)<br>`karakus2026transition` |
| [One more square above a grid](one-more-square-above-a-grid.pdf) (working manuscript) | [Waste forced by a single extra tile](../docs/adding-squares.md#the-first-extra-square) via a periodic weight | [LaTeX](one-more-square-above-a-grid.tex)<br>`karakus2026onemore` |
| [The cost of half a unit in square packing](the-cost-of-half-a-unit-in-square-packing.pdf) | [Half-integer lower bound](../docs/wasted-space.md#the-cost-of-half-a-unit-in-square-packing) and the phase argument for rectangles | [LaTeX](the-cost-of-half-a-unit-in-square-packing.tex)<br>`karakus2026halfunit` |
| [How little can half a unit cost?](how-little-can-half-a-unit-cost.pdf) | [Half-integer minimum](../docs/wasted-space.md#how-little-can-half-a-unit-cost) of $25/4$ for $k\ge6$ and [finite rectangle bounds](../docs/wasted-space.md#half-integer-rectangles) | [LaTeX](how-little-can-half-a-unit-cost.tex)<br>`karakus2026finitewaste` |

## Grid deficiency

How many tiles must we remove from a $k\times k$ grid before the rest fit in a smaller square? The minimum is asymptotic to $(64/18^{3/8})k^{3/8}$. Conversely, how large must a grid be for $d$ deletions to leave the required side unchanged on this and every larger grid? The starting side is asymptotic to $(9/32768)d^{8/3}$.

Both limits use the [lower bound proved in Lean](../SquarePacking/Deficiency/WallSequence.lean#L66) and [Hosono’s Theorem 2](https://github.com/wand125/square-packing/blob/b4ed315701592dab2b5013aa07f6d749369dcd5d/problems/square-deficiency/PAPER.md) for the upper estimate. The [Lean guide](../docs/lean.md#grid-deficiency) separates these inputs. The paper on fixed deletions also proves the converse and studies gaps between successive thresholds.

| Paper (PDF) | Results and proofs | Source and BibTeX key |
| --- | --- | --- |
| [The limiting grid deficiency in square packing](the-limiting-grid-deficiency-in-square-packing.pdf) (working manuscript) | [Limiting deficiency](../docs/grid-deficiency.md#the-limiting-grid-deficiency) and the [asymptotic starting size](../docs/grid-deficiency.md#growth-and-limits-of-the-starting-side) | [LaTeX](the-limiting-grid-deficiency-in-square-packing.tex)<br>`karakus2026gridlimit` |
| [Sharp grid deficiency in rectangles](sharp-grid-deficiency-in-rectangles.pdf) (working manuscript) | [Shortening one side](../docs/grid-deficiency.md#rectangle-deficiency), the [half-ratio on squares](../docs/grid-deficiency.md#shrinking-one-side-of-a-square) and the [uniform proof](../docs/verification.md#sharp-rectangle-deficiency) | [LaTeX](sharp-grid-deficiency-in-rectangles.tex)<br>`karakus2027rectangles` |
| [Fixed deletion thresholds in square packing](fixed-deletion-thresholds-in-square-packing.pdf) | [Finite thresholds](../docs/grid-deficiency.md#fixed-deletion-thresholds), the converse and [gaps between thresholds](../docs/grid-deficiency.md#gaps-between-starting-sides) | [LaTeX](fixed-deletion-thresholds-in-square-packing.tex)<br>`karakus2026thresholds` |
| [Two angle thresholds for square deficiency](two-angle-thresholds-for-square-deficiency.pdf) | [An explicit deletion bound](../docs/grid-deficiency.md#an-explicit-deletion-bound-for-every-grid) for every $k\ge2$ | [LaTeX](two-angle-thresholds-for-square-deficiency.tex)<br>`karakus2026effective` |
| [The cost of shrinking a perfectly tiled square](the-cost-of-shrinking-a-perfectly-tiled-square.pdf) | [A rectangle proof](../docs/grid-deficiency.md#the-cost-of-shrinking-a-perfectly-tiled-square) of the exponent $3/8$ | [LaTeX](the-cost-of-shrinking-a-perfectly-tiled-square.tex)<br>`karakus2026shrinking` |
| [Twelve steps and a reusable corner](twelve-steps-and-a-reusable-corner.pdf) | [Bounds on increases over 12 or more steps](../docs/grid-deficiency.md#twelve-steps-and-a-reusable-corner) | [LaTeX](twelve-steps-and-a-reusable-corner.tex)<br>`karakus2026twelvesteps` |
| [Square packing just below an integer](square-packing-just-below-an-integer.pdf) (working manuscript) | [Signed blocks](../docs/grid-deficiency.md#upper-coefficient) and a proposed one-sided $O(k^{1/3})$ error | [LaTeX](square-packing-just-below-an-integer.tex)<br>`karakus2026signedblocks` |

### Earlier arguments for grid deficiency

The [sharp lower bound](../docs/grid-deficiency.md#the-limiting-grid-deficiency) exceeds both earlier estimates. The proof adapts the local analysis and phase recovery from [revision `67b915fc4a47`](https://github.com/Hakkush-07/square-packing/blob/67b915fc4a47e7d2af7c763e2f30c10cb22c62d8/papers/separating-the-two-directions-in-square-packing.tex). It does not require the numerical recurrence or the proposed middle-angle extension. The original manuscripts and [their checks](../docs/verification.md#deficiency-coefficients) remain available.

| Paper (PDF) | Results and proofs | Source and BibTeX key |
| --- | --- | --- |
| [Separating the two directions in square packing](separating-the-two-directions-in-square-packing.pdf) (working manuscript) | [Earlier lower coefficient and phase recovery](../docs/grid-deficiency.md#lower-coefficient) | [LaTeX](separating-the-two-directions-in-square-packing.tex)<br>`karakus2026separated` |
| [Middle angles in square packing](middle-angles-in-square-packing.pdf) (working addendum) | [Proposed middle-angle extension](../docs/grid-deficiency.md#middle-angle-extension) | [LaTeX](middle-angles-in-square-packing.tex)<br>`karakus2026middleangles` |

## Orientations and tilt

At half-integer sides, three orientations attain the optimal order of waste. Four are necessary and sufficient to attain the [sharp leading coefficient](../docs/orientations.md#three-orientation-gap). The [comparison of orientation counts](../docs/orientations.md#theorems) also covers adding one tile, shrinking a grid and attaining the exact optimum.

| Paper (PDF) | Results and proofs | Source and BibTeX key |
| --- | --- | --- |
| [A four-orientation upper bound for square packing](a-four-orientation-upper-bound-for-square-packing.pdf) (working manuscript) | [Four orientations](../docs/orientations.md#a-four-orientation-upper-bound), a [three-orientation comparison](../docs/orientations.md#how-close-can-three-orientations-get) and [prescribed counts](../docs/orientations.md#upper-bounds-for-every-tile-count) | [LaTeX](a-four-orientation-upper-bound-for-square-packing.tex)<br>`karakus2026fourorientations` |
| [Three orientations suffice for optimal-order square packing](three-orientations-suffice-for-optimal-order-square-packing.pdf) (working manuscript) | [Waste with one, two or three orientations](../docs/orientations.md#the-cost-of-limiting-orientations) | [LaTeX](three-orientations-suffice-for-optimal-order-square-packing.tex)<br>`karakus2026threeorientations` |
| [Two-orientation square packing near integers](two-orientation-square-packing-near-integers.pdf) (working manuscript) | [Two orientations just above and below an integer](../docs/orientations.md#two-orientations-near-integers) | [LaTeX](two-orientation-square-packing-near-integers.tex)<br>`karakus2026twoorientations` |
| [How many orientations does strict compression need?](how-many-orientations-does-strict-compression-need.pdf) (working manuscript) | [How many orientations attain the optimal deletion order?](../docs/orientations.md#strict-compression) | [LaTeX](how-many-orientations-does-strict-compression-need.tex)<br>`karakus2026compressionangles` |
| [Three orientations are necessary at large noninteger optima](three-orientations-are-necessary-at-large-noninteger-optima.pdf) (working manuscript) | [When two orientations attain the exact optimum](../docs/orientations.md#noninteger-optima) | [LaTeX](three-orientations-are-necessary-at-large-noninteger-optima.tex)<br>`karakus2026nonintegeroptima` |
| [Upright squares and diamonds](upright-squares-and-diamonds.pdf) (working manuscript) | [Fixed angles of 0° and 45°](../docs/orientations.md#upright-squares-and-diamonds) | [LaTeX](upright-squares-and-diamonds.tex)<br>`karakus2026diamonds` |
| [Tilt scales and one extra square](tilt-scales-and-one-extra-square.pdf) (working manuscript) | [How many tiles must turn, and by how much?](../docs/orientations.md#how-many-tiles-must-turn) | [LaTeX](tilt-scales-and-one-extra-square.tex)<br>`karakus2026tiltscales` |
| [Which tilt thresholds can be sharp together?](which-tilt-thresholds-can-be-sharp-together.pdf) (working manuscript) | [Which limiting counts can occur together?](../docs/orientations.md#prescribing-the-limiting-counts) | [LaTeX](which-tilt-thresholds-can-be-sharp-together.tex)<br>`karakus2026tailprofiles` |

## Finite packings and general bounds

For a specific number of tiles, start with the [table of finite results](../docs/finite-square-packing.md#results-by-count). The growing area correction includes the five-unit theorem and gives stronger estimates at large scales. For a quick bound at any $n\ge36$, use the three-term formula.

| Paper (PDF) | Results and proofs | Source and BibTeX key |
| --- | --- | --- |
| [A growing area correction for square packing](a-growing-area-correction-for-square-packing.pdf) (working manuscript) | [Five-unit bound](../docs/finite-square-packing.md#five-units-above-the-area-bound) and [growing correction](../docs/finite-square-packing.md#a-growing-area-correction) | [LaTeX](a-growing-area-correction-for-square-packing.tex)<br>`karakus2026growth` |
| [A simple lower bound for square packing](a-simple-lower-bound-for-square-packing.pdf) (working manuscript) | [A three-term lower bound](../docs/finite-square-packing.md#a-three-term-lower-bound) for every $n\ge36$ | [LaTeX](a-simple-lower-bound-for-square-packing.tex)<br>`karakus2026simple` |
| [Tapered interpolation for square packing](tapered-interpolation.pdf) (working manuscript) | [An affine lower bound and a recurrence across tile counts](../docs/finite-square-packing.md#tapered-interpolation) | [LaTeX](tapered-interpolation.tex)<br>`karakus2026interpolation` |
| [Seven deletions from a square grid](seven-deletions-from-a-square-grid.pdf) | [Seven deletions at sides 11–14](../docs/finite-square-packing.md#seven-deletions-from-a-square-grid) and the [range from 10 with the report at 93](../docs/grid-deficiency.md#guarantees-for-larger-grids) | [LaTeX](seven-deletions-from-a-square-grid.tex)<br>`karakus2026sevendeletions` |
| [Six deletions from a square grid](six-deletions-from-a-square-grid.pdf) | [Six deletions from side nine onward](../docs/finite-square-packing.md#six-deletions-from-a-square-grid) and the [range from six with three reports](../docs/grid-deficiency.md#guarantees-for-larger-grids) | [LaTeX](six-deletions-from-a-square-grid.tex)<br>`karakus2026sixdeletions` |
| [A counterexample to Nagamochi’s scoring lemma and a new rectangle packing bound](strip-measure.pdf) | [Strip measure and minimum side lengths](../docs/square-packing.md#minimum-side-lengths-from-the-strip-measure) | [arXiv 2609.37410](https://arxiv.org/abs/2609.37410)<br>`karakus2026stripmeasure` |
| [Unit squares in strips of width below two](unit-squares-in-strips-of-width-below-two.pdf) (working manuscript) | [Minimum height in narrow rectangles](../docs/square-packing.md#narrow-rectangles) and [verification scope](../docs/verification.md#narrow-rectangles) | [LaTeX](unit-squares-in-strips-of-width-below-two.tex)<br>`karakus2026narrow` |

## Constructions and classical packings

Each of the three [Göbel families](../docs/goebel-packings.md#when-can-these-packings-be-improved) admits a strictly smaller packing above 586 tiles, even after upright extensions. The 688-tile example shows why the freedom to move boundary tiles matters.

| Paper (PDF) | Results and proofs | Source and BibTeX key |
| --- | --- | --- |
| [Smaller squares for Göbel packings](smaller-squares-for-goebel-packings.pdf) (working manuscript) | [Smaller packings above 586 tiles](../docs/goebel-packings.md) and [bounds for every count](../docs/goebel-packings.md#bounds-for-every-tile-count) | [LaTeX](smaller-squares-for-goebel-packings.tex)<br>`karakus2026goebel` |
| [Changing the outer layer of a Göbel square](changing-the-outer-layer-of-a-goebel-square.pdf) (working manuscript) | [At most 672 tiles on a smaller board with 108 positions fixed](../docs/goebel-packings.md#changing-the-outer-layer) | [LaTeX](changing-the-outer-layer-of-a-goebel-square.tex)<br>`karakus2026ring` |
| [Thirteen squares that prevent compression](thirteen-squares-that-prevent-compression.pdf) | [Local optimality from 13 squares in a staircase](../docs/square-packing.md#local-optimality-of-staircase-packings) | [LaTeX](thirteen-squares-that-prevent-compression.tex)<br>`karakus2026thirteen` |
| [Extra squares and a fixed tilt](extra-squares-and-a-fixed-tilt.pdf) | [One tilt for all large grids](../docs/adding-squares.md#one-tilt-for-all-large-grids) and [the limit of parallel stacks](../docs/adding-squares.md#the-limit-of-parallel-stacks) | [LaTeX](extra-squares-and-a-fixed-tilt.tex)<br>`karakus2026fixedtilt` |
| [Tilted rows above a square grid](tilted-rows-above-a-square-grid.pdf) | [Explicit tilted rows](../docs/adding-squares.md#tilted-rows-below-three-fifths) below side $k+3/5$ | [LaTeX](tilted-rows-above-a-square-grid.tex)<br>`karakus2026tiltedrows` |

## Square covering

How much tile area goes into overlap and overhang when unit squares must cover every point? The first paper finds the order at every large side. The second gives the sharp coefficient when $(\lceil L\rceil-L)L^{3/7}\to\infty$ and compares the cost of [crossing an integer](../docs/square-covering.md#why-a-tiny-increase-matters) in covering and packing. Both link to the [Lean proofs](../docs/lean.md#square-covering).

| Paper (PDF) | Results and proofs | Source and BibTeX key |
| --- | --- | --- |
| [Covering a square with unit squares](covering-a-square-with-unit-squares.pdf) (working manuscript) | [Three ranges of excess](../docs/square-covering.md#approaching-an-integer-from-below), [three orientations](../docs/square-covering.md#how-the-bands-work) and [strict enlargement](../docs/square-covering.md#why-a-tiny-increase-matters) | [LaTeX](covering-a-square-with-unit-squares.tex)<br>`karakus2026coveringprofile` |
| [The leading cost of covering a square](the-leading-cost-of-covering-a-square.pdf) (working manuscript) | [Sharp coefficient](../docs/square-covering.md#sharp-coefficient), [comparison with packing](../docs/square-covering.md#covering-excess-and-packing-waste) and [the inverse law](../docs/square-covering.md#largest-side-for-a-fixed-count) | [LaTeX](the-leading-cost-of-covering-a-square.tex)<br>`karakus2026sharpcovering` |

## Higher-dimensional packing

The cube transfer gives $c_3^\ast(k)\ge 7c_2^\ast(k)/6$ for $k\ge2$ and a [lower bound for cubic deficiency at large sides](../docs/cubic-asymptotics.md#a-lower-bound-from-the-planar-coefficient). Each uses a [different orientation check](../docs/verification.md#finite-transfers-from-the-plane). The general transfer to arbitrary dimension is independent of these checks.

Lean verifies both upper bounds in the cubic asymptotics paper, $O(L^{3/2})$ for waste (Section 10) and $O(k^{11/8})$ for deficiency (Section 9). Theorem 1.2 assumes the selected-line counting estimate and Theorem 1.3 assumes the boundary phase estimate. The manuscript’s derivations of these inputs are under review.

| Paper (PDF) | Results and proofs | Source and BibTeX key |
| --- | --- | --- |
| [From square packing to cube packing](from-square-packing-to-cube-packing.pdf) | [Finite transfers](../docs/cubic-asymptotics.md#packing-cubes-in-three-dimensions) and the [cubic lower limit](../docs/cubic-asymptotics.md#a-lower-bound-from-the-planar-coefficient) | [LaTeX](from-square-packing-to-cube-packing.tex)<br>`karakus2026cubetransfer` |
| [From square packing to hypercube packing](from-square-packing-to-hypercube-packing.pdf) | [Waste and grid deletions in arbitrary dimension](../docs/hypercube-packing.md#packing-hypercubes-in-arbitrary-dimension) | [LaTeX](from-square-packing-to-hypercube-packing.tex)<br>`karakus2026hypercubetransfer` |
| [Asymptotic bounds for deficiency and wasted volume in cube packing](asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.pdf) (working manuscript) | [Upper bounds for waste and deficiency](../docs/cubic-asymptotics.md) · [Conditional lower bounds](../docs/cubic-asymptotics.md#lower-bounds-in-the-working-manuscript) | [LaTeX](asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.tex)<br>`karakus2026cubeasymptotics` |
| [Twenty-two unit cubes require a cube of side three](twenty-two-unit-cubes-require-a-cube-of-side-three.pdf) | [A symmetric set of 21 points](../docs/finite-cube-packing.md#why-22-cubes-need-side-three) | [LaTeX](twenty-two-unit-cubes-require-a-cube-of-side-three.tex)<br>`karakus2026twentytwocubes` |
| [Twenty squares from 114 cubes](twenty-squares-from-114-cubes.pdf) | [Square-containing sections](../docs/finite-cube-packing.md#twenty-squares-from-114-cubes) and de Winter’s $s(20)=5$ | [LaTeX](twenty-squares-from-114-cubes.tex)<br>`karakus2026squaresections` |

## Piercing and related problems

The planar piercing paper gives the sharp density $2/\sqrt{3}$ for a set of points meeting every unit square. The other two papers allow [fractional weights](../docs/unavoidable-sets.md#three-ways-to-count) and ask how little total mass suffices.

| Paper (PDF) | Results and proofs | Source and BibTeX key |
| --- | --- | --- |
| [On the optimal piercing density of unit squares](on-the-optimal-piercing-density-of-unit-squares.pdf) | [Sharp planar density](../docs/piercing-density.md#piercing-unit-squares-in-the-plane) and [the periodic equality case](../docs/piercing-density.md#the-periodic-equality-case) | [LaTeX](on-the-optimal-piercing-density-of-unit-squares.tex)<br>`karakus2026piercing` |
| [Bounded savings for square covering measures](bounded-savings-for-square-covering-measures.pdf) (working manuscript) | [Rectangle savings and common angle lists](../docs/covering-measures.md) · [Uniform agreement for selectors](../docs/covering-measures.md#directional-selectors) | [LaTeX](bounded-savings-for-square-covering-measures.tex)<br>`karakus2026covering` |
| [Fractional piercing at side three](fractional-piercing-at-side-three.pdf) | [Weighted piercing of unit cubes in a cube of side three](../docs/unavoidable-sets.md#fractional-piercing-at-side-three) | [LaTeX](fractional-piercing-at-side-three.tex)<br>`karakus2026fractionalpiercing` |
| [Two columns for the centered square maximal inequality](two-columns-for-the-centered-square-maximal-inequality.pdf) | [Weak type $(1,1)$ bound and integer checks](../byproducts/hardy-littlewood/README.md) | [LaTeX](two-columns-for-the-centered-square-maximal-inequality.tex)<br>`karakus2026twocolumns` |

## Citation notes

For a mathematical result, cite its paper using the key above and the [BibTeX file](citations.bib). For the Lean proofs and verification code, cite [the repository](../CITATION.cff).

**Five-unit bound.** *A growing area correction for square packing* includes the five-unit theorem and the growing bound with their common perimeter and flux estimates. For the separate versions at revision `67b915f`, see [Five units above the area bound](https://github.com/Hakkush-07/square-packing/blob/67b915fc4a47e7d2af7c763e2f30c10cb22c62d8/papers/five-units-above-the-area-bound.pdf) ([LaTeX](https://github.com/Hakkush-07/square-packing/blob/67b915fc4a47e7d2af7c763e2f30c10cb22c62d8/papers/five-units-above-the-area-bound.tex), `karakus2026fiveunits`) and [A growing area correction for square packing](https://github.com/Hakkush-07/square-packing/blob/67b915fc4a47e7d2af7c763e2f30c10cb22c62d8/papers/a-growing-area-correction-for-square-packing.pdf) ([LaTeX](https://github.com/Hakkush-07/square-packing/blob/67b915fc4a47e7d2af7c763e2f30c10cb22c62d8/papers/a-growing-area-correction-for-square-packing.tex), `karakus2026growth`).

**Seventeen cubes.** Cite Hakan Karakuş, *Seventeen cubes and the 42 marks*, Square Packing repository (2026), revision `f87a048`, with the key `karakus2026seventeencubes`. [Proof at this revision](https://github.com/Hakkush-07/square-packing/blob/f87a04859c27c63857464c8253254f3d59316ed0/results/finite-cube-packing.md#seventeen-cubes-and-the-42-marks) · [Verification commands](https://github.com/Hakkush-07/square-packing/blob/f87a04859c27c63857464c8253254f3d59316ed0/docs/verification.md#side-three). The [finite cube catalog](../docs/finite-cube-packing.md) also gives the independent 21-point method and the weighted argument.

For older links to `main/results/`, use the same filename and section in [`main/docs/`](../docs/) or open the [last snapshot before the move](https://github.com/Hakkush-07/square-packing/tree/eded2dcbab72b6fbb4a9354e29db55b1489490a9/results). Links to specific revisions still point to the original pages.

## Typesetting

The manuscripts with local sources share [squarepacking.sty](squarepacking.sty) for page geometry, typography, theorem styles and [notation](../docs/notation.md). Each title block contains only the paper title and the author’s name. The strip-measure preprint is provided as a PDF.

Use `s_d(n)` for a dimension and `\withangles{s}{j}(n)` for at most $j$ orientations. The same convention applies to $P$, $W$ and $D$. Write `P_d(k^-)` for the count strictly below side $k$, and `\cstar(k)` or `\cstar_d(k)` for the last deletion count that still forces side $k$. Define the quantities used in each paper when they first appear.

The first diagram in *Smaller squares for Göbel packings* reads the [certified CSV](../verification/external/goebel/data/packing.csv) directly from the repository.

Run the following command from `papers/` with latexmk 4.84 or newer. It keeps working files in `.build/papers/` at the repository root and copies the finished PDFs beside their sources.

```sh
latexmk -pdf *.tex
```
