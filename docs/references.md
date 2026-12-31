# Mathematical references

[Results](../README.md#results) · [Papers by Hakan Karakuş](../papers/README.md) · [Related projects and contributors](projects.md)

**Why do six unit squares need side three when five fit at side $2+1/\sqrt2$?** [Erich Friedman’s illustrated survey](https://erich-friedman.github.io/papers/squares/squares.html) introduces the smallest side $s(n)$ that holds $n$ unit squares. The same question for larger grids leads to [grid deficiency](grid-deficiency.md).

[Walter Stromquist (2003)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v10i1r8/pdf/) shows that eleven is the first count at which upright squares and $45^\circ$ diamonds cannot attain the optimum. The [orientation bounds](orientations.md#the-cost-of-limiting-orientations) ask what happens when we can choose the angles ourselves.

## Wasted space and orientations

Write $W(x)$ for the least uncovered area in a square of side $x$. A construction bounds it from above. A lower bound must account for every packing.

| Source | Contribution | Where it leads |
| --- | --- | --- |
| [Erdős and Graham (1975)](https://fanchung.ucsd.edu/ron/papers/75_06_squares.pdf) | They constructed packings with waste $O(x^{7/11})$. | [The order of waste](wasted-space.md#main-results) |
| [Roth and Vaughan (1978)](https://doi.org/10.1016/0097-3165(78)90005-5) | At side $k+1/2$ every packing wastes at least a constant times $\sqrt k$. | [Why half a unit matters](wasted-space.md#a-half-unit-shift-reverses-the-grid-phase) |
| [Chung and Graham (2020), Challenge 3](https://fanchung.ucsd.edu/wp/spacking.pdf#page=12) | Can the lower exponent $1/2$ be increased by a fixed positive amount? | [The sharp exponent $3/5$](wasted-space.md#the-cost-of-half-a-unit-in-square-packing) |
| [Bui](https://arxiv.org/abs/2508.04603v2) and [McClenagan](https://arxiv.org/abs/2602.01484), preprints | Both obtain $W(x)=O(x^{3/5})$. The construction here adapts McClenagan’s alternating staircases. | [Three orientations suffice](orientations.md#how-the-third-orientation-helps) · [Bui’s slanted wall question](related-problems.md#a-slanted-wall) |

## Shrinking and enlarging a grid

How many tiles must leave a $k\times k$ grid before it fits below side $k$? In the other direction, how far must the walls move to admit one extra tile?

| Source | Contribution | Where it leads |
| --- | --- | --- |
| Sungjoon Ryu, [lower bound](https://doi.org/10.5281/zenodo.23213564) and [upper bound](https://doi.org/10.5281/zenodo.23278927) preprints | Shrinking the grid requires $\Omega(k^{1/3})$ deletions. Ryu’s [construction](https://github.com/squarepacker/k2-minus-c-upper) uses $O(k^{3/8})$. | [Matching the upper exponent](grid-deficiency.md#the-cost-of-shrinking-a-perfectly-tiled-square) |
| [Hiroaki Hosono, Theorems 1 and 2](https://github.com/wand125/square-packing/blob/b4ed315701592dab2b5013aa07f6d749369dcd5d/problems/square-deficiency/PAPER.md) · [Announcement](https://github.com/jlevy/squares/issues/1249) | Theorem 1 gives an explicit upper bound for every $k\ge2$. Theorem 2 and §10 give the matching upper coefficient $64/18^{3/8}$ with error $O(k^{7/20})$. | [Uniform bounds](grid-deficiency.md#guarantees-for-larger-grids) · [Limiting grid deficiency](grid-deficiency.md#the-limiting-grid-deficiency) |
| [Evan Daniel’s note](https://github.com/evand/square-packing/blob/dcf08a68d1a1e1c7f17a62fa3dfcf3c58391e532/notes/above-integer-lower-bounds-2026-12-13.md) | Daniel proved $s(k^2+1)-k\gtrsim k^{-1/2}$ and identified $k^{-2/5}$ as the target. | [The first extra square](adding-squares.md#the-first-extra-square) · [Several extra squares](adding-squares.md#adding-several-squares) |

## Finite packings and rectangles

| Source | Contribution | Where it leads |
| --- | --- | --- |
| [Göbel (1979), §1](https://ir.cwi.nl/pub/12685/12685D.pdf#page=187) | Staircases of upright squares leave room for a tilted block. | [Illustrated families](goebel-packings.md) · [When smaller packings exist](goebel-packings.md#when-can-these-packings-be-improved) |
| [Kearney and Shiu (2002)](https://doi.org/10.37236/1631) and [Bentz (2010)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r126/pdf/) | Their proofs give $s(6)=3$ and $s(13)=4$, respectively. Both grids still need their full side after three deletions. | [How planar results force cubic side lengths](cubic-asymptotics.md#what-the-transfer-gives-at-side-three) |
| [Evan Daniel, *Squares in Rectangles*](https://evand.github.io/square-packing/rect/) | Daniel determines which rectangles hold three, four or five squares and uses separating lines to study longer rows. | [The height formula for any count at width below two](square-packing.md#narrow-rectangles) |

For the finite checks behind [six, seven and eight deletions](grid-deficiency.md#fixed-deletion-thresholds), see the [certificate sources](projects.md#finite-certificates).

## Square covering

For [covering by unit squares](square-covering.md), approaching a grid from below and enlarging it by any positive amount give different costs.

| Source | Contribution | Where it leads |
| --- | --- | --- |
| [Soifer (2006)](https://doi.org/10.1016/j.jcta.2005.08.005) and [Soifer (2010), pp. 36–37](https://www.wfnmc.org/mc20101.pdf#page=10) | Problem 5 asks for the count just above an integer. Conjecture 14 predicts a square-root increase. | [The jump has order $k^{3/5}$](square-covering.md#why-a-tiny-increase-matters) |
| [*Wasted area in a square packed with unit squares*, §5.5](https://hexagonmath.org/pdf/2611.01452v1) | The packing argument uses transport and a diagonal frequency. The manuscript also asks about covering. | [Transport through overlaps](square-covering-transport.md) |
| [X. Li, three-phase packing bounds](https://github.com/lixc21/square-packing/tree/4070f3cc76f126a5db341c4f28f7589e13ab83e0) | Movable cuts and tests against the fixed grid give methods for studying small distances to an integer. | [Three covering ranges](square-covering.md#approaching-an-integer-from-below) · [Adaptations and credit](projects.md#from-packing-to-covering) |
| [The Squares Project, Q-008](https://squaremath.org/asymptotics.html) | How does covering excess compare with packing waste away from integers? | [Shared coefficient and an example near a grid](square-covering.md#covering-excess-and-packing-waste) |

## Cubes and piercing

| Source | Contribution | Where it leads |
| --- | --- | --- |
| [Mohsen Karimi, preprint](https://www.preprints.org/manuscript/202611.0598) | Three tilted bands allow a cubic grid to shrink after $O(k^{3/2})$ deletions. | [The shell construction with exponent $11/8$](cubic-asymptotics.md#the-shell-construction-and-strict-compression) |
| [Bašić and Slivková (2018), §6](https://people.dmi.uns.ac.rs/~bojan.basic/papers/square_pak%20new.pdf#page=17) | They conjectured a limiting density of $2/\sqrt3$ for points that hit the interior of every unit square. | [Finite piercing numbers](unavoidable-sets.md#integer-sides-in-the-plane) · [Proof of the limit](piercing-density.md#piercing-unit-squares-in-the-plane) |

## Centered square averages

[Problem 47](https://teorth.github.io/optimizationproblems/constants/47a.html) concerns the centered maximal operator over axis-parallel squares in the plane. The [two-column lower bound](../byproducts/hardy-littlewood/README.md) uses [Lin’s recursive construction](https://github.com/CoolRmal/centered-maximal-constant/tree/82c71aca752f479625b0bce9d70b84c80ebc34fc/CenteredMaximal/Recursive) and the density correction in [Ye’s manuscript](https://doi.org/10.5281/zenodo.25750179).
