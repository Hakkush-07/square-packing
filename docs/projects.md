# Related projects and contributors

[Results](../README.md#results) · [Mathematical references](references.md) · [Verification guide](verification.md)

Some proofs cite an exact value from another project. Others adapt a packing, build on a geometric argument or use Lean code directly. The [eight-deletion theorem](#where-the-eight-deletion-result-comes-from) illustrates how these contributions fit together.

## Packing catalogues and data

**[The Squares Project](https://squaremath.org/)** collects packings, bounds and [proof discussions](https://github.com/jlevy/squares/issues). The [grid comparison for $6\le x<10$](wasted-space.md#when-can-a-packing-beat-the-grid) uses [32 lower bounds](../verification/external/square-packing/data/survey.csv) from Joshua Levy’s project. Each row credits the contributor and links to the case. The proof of the [sharp half-integer minimum](wasted-space.md#how-little-can-half-a-unit-cost) is independent of these bounds. [Source and license](../verification/external/square-packing/PROVENANCE.md) · [How the bounds enter the proof](../verification/external/square-packing/README.md#local-and-cited-inputs)

The [grid deficiency table](grid-deficiency.md#values-and-bounds-by-grid-size) uses packings from the Squares Project atlas. The [certificate guide](../verification/external/grid-deficiency/README.md) credits the original constructions and explains how the drawings give rational coordinates for the offline checks.

**[David Ellsworth’s Squares in Squares](https://kingbird.myphotos.cc/packing/squares_in_squares.html)** builds on Erich Friedman’s illustrated catalogue. Its Göbel families supply [comparison values](goebel-packings.md#individual-upper-bounds). The certificate for 1,765 tiles adapts a [Hajba–Ellsworth layout](https://kingbird.myphotos.cc/packing/square-1765.svg).

**[goodpjw2008’s packing dataset](https://www.kaggle.com/datasets/goodpjw2008/squares-in-squares-union-register-packings)** supplied a layout of 972 squares in version 265. Two blocks adapted from it fit together with two upright grids in the [1,309-square construction](goebel-packings.md#1309-squares-in-four-rectangles). The [credit table](../verification/external/goebel/data/credits.csv) includes the original contributors to that layout and 38 others. [Source version, adaptations and license](../verification/external/goebel/README.md#sources-and-licenses)

Version 275 includes the [688-square packing](goebel-packings.md#changing-the-outer-layer) credited to sigmaborov and emanuelemiranda. Joost de Winter posted the [exact certificate](https://github.com/jlevy/squares/issues/1432). This packing supplies the last comparison needed for the [common Göbel cutoff of 586](https://github.com/jlevy/squares/issues/1446).

## Lean proofs and geometric methods

**[Evan Daniel’s Square Packing Atlas](https://evand.github.io/square-packing/)** includes constructions and formal proofs. This repository builds two groups of Daniel’s Lean modules.

| Original work | How it is used here |
| --- | --- |
| [Bounds just above an integer](https://github.com/jlevy/squares/issues/1245) | The proof of the [sharp $k^{-2/5}$ bound](adding-squares.md#the-first-extra-square) uses Daniel’s [signed tile inequality](../vendor/evand/above-int/AboveInt/SignedTileBound.lean#L1869) and his [bound on tilt energy in terms of waste outside the slits](../vendor/evand/above-int/AboveInt/SlitEnergy.lean#L739). |
| [Ryu’s planar staircase, formalized by Daniel](https://evand.github.io/square-packing/k2c/) | The planar exponent $2/5$ gives the earlier [cubic upper bound with exponent $7/5$](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L57). The [bound with exponent $11/8$](cubic-asymptotics.md#the-shell-construction-and-strict-compression) uses the four-orientation construction. |
| [Daniel’s rectangle convention](../vendor/evand/Sqpack/Conjectures.lean#L214) | The [packing definitions agree](../SquarePacking/Geometry/Sqpack.lean#L26). Lean identifies [exactly which deletions preserve optimality](../SquarePacking/Deficiency/Rectangle/Daniel.lean#L14) in terms of [rectangle deficiency](grid-deficiency.md#rectangle-deficiency). |

[Daniel’s source revisions, local changes and license](../vendor/evand/README.md)

**[Hiroaki Hosono](https://github.com/wand125/square-packing)** developed covering measures and periodic walls used in the [sharp half-integer minimum](wasted-space.md#how-little-can-half-a-unit-cost). The [certificate notes](../verification/external/square-packing/PROVENANCE.md#periodic-fields-and-verifier) describe how these ideas combine with Joost de Winter’s repeated strips. His [Theorem 2 and §10](https://github.com/wand125/square-packing/blob/b4ed315701592dab2b5013aa07f6d749369dcd5d/problems/square-deficiency/PAPER.md) give the upper estimate used in the [grid deficiency limit](grid-deficiency.md#the-limiting-grid-deficiency).

The [rectangle upper bound](grid-deficiency.md#one-band-for-an-upper-bound) uses the right band from the same construction. The [verification guide](verification.md#the-right-band-estimate) identifies the count and estimates for each end before Hosono sums over both bands.

In higher dimensions Hosono’s centre criterion handles two hypercubes through dimension six. The [extension to dimension seven](hypercube-packing.md#two-cubes-through-dimension-seven) uses separate certificates. [Source and checks](../verification/external/dimension-seven/README.md) · [License](../verification/external/dimension-seven/Hosono-MIT-LICENSE)

**[Yongxi Lin](https://github.com/CoolRmal/centered-maximal-constant)** developed a weighted lattice and a recursive filling argument for the centered maximal inequality. The [two-column construction](../byproducts/hardy-littlewood/README.md) uses [seven Lean files from Lin’s project](../vendor/lin/README.md) and builds on [Zi-Ning Ye’s adaptive background and normalization](https://doi.org/10.5281/zenodo.25750179).

## From packing to covering

The [two square covering papers](../papers/README.md#square-covering) adapt geometric and analytic arguments for packing. In a cover, several tiles can contribute at the same point. The proofs track the extra layers inside the square and the tile area outside it.

- The anonymous manuscript [*Wasted area in a square packed with unit squares*](https://hexagonmath.org/pdf/2611.01452v1), contributed by Alex Gerko under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), supplies the ideas behind the currents, diagonal Fourier test and stripe argument. The [covering transport proof](square-covering-transport.md) distinguishes sums over whole tiles from the contribution of a single owner.
- [X. Li’s three-phase packing bounds](https://github.com/lixc21/square-packing/tree/4070f3cc76f126a5db341c4f28f7589e13ab83e0) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)), described in the [Squares Project review](https://github.com/jlevy/squares/blob/main/docs/project/reviews/review-2026-12-30-li-1506-three-phase-waste.md), motivate the movable cuts, choice of scales, smooth cutoffs and fixed-grid test in the [covering profile](square-covering.md#approaching-an-integer-from-below).
- The [sharp covering paper](../papers/the-leading-cost-of-covering-a-square.pdf) adapts Karakuş’s [packing argument](../papers/sharp-waste-at-a-fixed-fractional-part.pdf) and the diagrams of moving windows and staggered contacts. In the covering version the trimmed contacts overlap. Their common area is [charged once](square-covering.md#one-excess-budget-for-both-directions).

## Finite certificates

**[Poojan Vachharajani](https://github.com/pj-mathematician/square-packing-proofs)** proved [$s(190)=14$](https://github.com/jlevy/squares/issues/1261) and proposed extending the walls periodically. **[Joost de Winter](https://github.com/JoostdeWinter/square-packing)** proved the [six-deletion cases at sides 10 through 31](https://github.com/jlevy/squares/issues/1290). The [uniform proof here](finite-square-packing.md#six-deletions-from-a-square-grid) adds side nine and adjusts the wall weights so that the saving stays constant as the walls grow. [Line data and checkers for six deletions](../verification/external/six-deletions/README.md#sources-and-licenses) · [Adaptations for seven](../verification/external/seven-deletions/README.md#sources-and-licenses)

The [tapered interpolation theorem](finite-square-packing.md#tapered-interpolation) adapts de Winter’s [contraction and chord estimates](https://github.com/jlevy/squares/issues/1352). The calculator uses the 62 repeating patterns from his [December 26 distribution](https://github.com/JoostdeWinter/square-packing/tree/d195a28736859a7d4ecf3ee71029f51f2d2808e1/lower_bounds_dec26_walls). [Local witnesses and license](../verification/external/interpolation/README.md#source-and-license)

For the [five-unit bound](finite-square-packing.md#five-units-above-the-area-bound), the proof uses [Daniel’s signed tile estimate](../vendor/evand/above-int/AboveInt/SignedTileBound.lean#L1836) near the lower grid and [cyanseek’s contraction estimate](https://github.com/jlevy/squares/issues/1379) near the upper grid. The finite calculation also uses [de Winter’s deletion bound](https://squaremath.org/result/t-458.html).

### Where the eight-deletion result comes from

The [combined theorem](finite-square-packing.md#combined-range) gives $s(k^2-8)=k$ for every $k\ge13$. Some sources supply an equality directly. Others supply data or code for a new proof.

| Side $k$ | Contribution |
| --- | --- |
| 13 through 15 | The proof cites de Winter’s reports for [161](https://github.com/jlevy/squares/issues/1561), [188](https://github.com/jlevy/squares/issues/1549) and [217](https://github.com/jlevy/squares/issues/1486) squares. |
| 16 | The proof cites [Vachharajani’s $s(248)=16$](https://github.com/jlevy/squares/issues/1444). |
| 17 and 18 | The [new certificates for 281 and 316 squares](../verification/external/eight-deletions/selectors/README.md#finding-the-fields) expand and reoptimize Vachharajani’s table for 248. [Source files and changes](../verification/external/eight-deletions/selectors/NOTICE) |
| 19 through 21 | The [three proofs](finite-square-packing.md#eight-deletions-from-a-square-grid) refine de Winter’s side-22 measure. The verifier adapts code from [asa.jp](https://github.com/asa20261224/squares-k2-minus-8) and de Winter. [Versions and licenses](../verification/external/eight-deletions/README.md#sources) |
| 22 and 23 | The proof cites [de Winter at 22](https://github.com/jlevy/squares/issues/1416) and [Tessera at 23](https://github.com/jlevy/squares/issues/1405). |
| From 24 onward | The proof cites [asa.jp’s uniform result following Vachharajani](https://github.com/jlevy/squares/issues/1399). |

### Nine and ten deletions

The [nine-deletion certificates](../verification/external/nine-deletions/README.md#attribution) for sides 17–26 adapt de Winter’s selector method and verifier. The fit at side 20 starts from his table for 217 squares. The [opposite-wall chain argument](../verification/external/nine-deletions/CHAINS.md) extends his proof at side 27 to include shifted selectors and point masses.

| Planar deletions | Sides covered by reports | Source |
| --- | --- | --- |
| 9 | 27–31 | De Winter at [27](https://github.com/jlevy/squares/issues/1512), [28–29](https://github.com/jlevy/squares/issues/1498), [30](https://github.com/jlevy/squares/issues/1496) and [31](https://github.com/jlevy/squares/issues/1490) |
| 9 | From 32 | [asa.jp, T-548](https://squaremath.org/result/t-548.html) · [Proof and code](https://github.com/asa20261224/squares-k2-minus-9/tree/fe374ed5898eb224bfd5237345328c46210ced64) |
| 10 | 40–41 | De Winter at [40](https://github.com/jlevy/squares/issues/1500) and [41](https://github.com/jlevy/squares/issues/1496) |
| 10 | From 42 | [asa.jp, T-555](https://squaremath.org/result/t-555.html) |

The [threshold deductions](../SquarePacking/Deficiency/Thresholds/Deletions.lean#L54) take these results as hypotheses. The [grid tables](grid-deficiency.md#fixed-deletion-thresholds) mark where a reported input changes the bound.
