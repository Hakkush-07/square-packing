# Packing unit squares

[All results](../README.md#results) · [Notation](notation.md) · [Theorems](#theorems) · [Verification](#verification) · [Reproduce the proofs](verification.md) · [Related problems](related-problems.md)

**How small a square can hold $n$ unit squares?** Write $s(n)$ for the least possible side. Each tile can move and rotate independently. Boundaries may touch, but interiors must be disjoint.

We can also fix the side $x$ and ask how many tiles fit. If the largest count is $P(x)$, the [least uncovered area](wasted-space.md) is $W(x)=x^2-P(x)$. At every positive integer side $k$, a square grid holds exactly $k^2$ tiles and wastes no area.

## Theorems

[Large grids](#growth-and-compression) · [Orientations and tilt](#orientations-and-tilt) · [Finite packings](#finite-square-packings) · [General bounds](#general-bounds-by-tile-count) · [Göbel packings](#göbel-packings) · [Rectangles](#rectangle-packing) · [Narrow strips](#narrow-rectangles) · [Proof coverage](verification.md#proof-coverage)

### Growth and compression

Start with a $k\times k$ grid and allow every tile to move. Let $D(k)$ be the fewest deletions that let the remaining tiles fit in a smaller square. Write $f\sim g$ when $f/g\to1$. The symbols $\Theta$ and $\gtrsim$ allow constant factors.

| Question | Leading term as $k\to\infty$ | Proof |
| --- | --- | --- |
| <a id="the-cost-of-half-a-unit-in-square-packing"></a>[How much area is wasted at side $k+1/2$?](wasted-space.md#the-cost-of-half-a-unit-in-square-packing) | $W(k+1/2)\sim\frac{10}{3}(6\sqrt{2})^{2/5}k^{3/5}$ | [Lean](../SquarePacking/WastedSpace.lean#L136) · [Paper](../papers/sharp-waste-at-a-fixed-fractional-part.pdf) |
| [How much extra side does one more tile need?](adding-squares.md#the-first-extra-square) | $s(k^2+1)-k\sim\frac{10}{3}3^{2/5}k^{-2/5}$ | [Lean](../SquarePacking/WastedSpace/Transition.lean#L108) · [Paper](../papers/the-first-extra-square-and-the-waste-transition.pdf) |
| [How many deletions allow a smaller square?](grid-deficiency.md#the-limiting-grid-deficiency) | $D(k)\sim\frac{64}{18^{3/8}}k^{3/8}$ | [Lean lower bound](../SquarePacking/Deficiency/WallSequence.lean#L66) and [Hosono’s cited upper bound](verification.md#the-limiting-grid-deficiency) · [Limit in Lean](../SquarePacking/Deficiency/SharpLimit.lean#L36) · [Paper](../papers/the-limiting-grid-deficiency-in-square-packing.pdf) |
| [What if one side may stay at $k$?](grid-deficiency.md#shrinking-one-side-of-a-square) | $d(k)\sim\frac{32}{18^{3/8}}k^{3/8}$ | [Lean lower bound](../SquarePacking/Deficiency/Rectangle/Lower.lean#L44) and [Hosono’s right band](verification.md#the-right-band-estimate) · [Limit in Lean](../SquarePacking/Deficiency/Rectangle/Diagonal.lean#L20) · [Paper](../papers/sharp-grid-deficiency-in-rectangles.pdf) |

#### Between consecutive integer sides

The extra tile count equals the added area minus the waste, so $P(k+r)-k^2=2kr+r^2-W(k+r)$. Set $A=\frac{10}{3}3^{2/5}$. The [uniform waste formula](wasted-space.md#one-formula-across-the-row) holds throughout $0\le r\le1$, even when $r$ varies with $k$. [Lean](../SquarePacking/WastedSpace/Row.lean#L20)

```math
W(k+r)=\min\lbrace 2kr,\,2A(1-r)^{2/5}k^{3/5}\rbrace+o(k^{3/5}).
```

![Waste between consecutive grids. From side 2 to 3 the count goes from four to five to nine. At fixed positive offset the limiting normalized waste decreases from a right limit of twice A to zero.](assets/between-grids.svg)

**Read both plots at the same offset $r$.** At side $2.5$ only four tiles fit, leaving $2.25$ units of area in yellow. [Göbel’s fifth tile](https://squaremath.org/cases/5.html) first fits at $r=1/\sqrt2$. [Six tiles require side three](https://doi.org/10.37236/1631), where nine fit, so the next drop is $D(3)=4$. Open circles show one-sided limits and filled dots show attained values. [Watch the packing change](wasted-space.md#packing-sweep).

The lower plot shows the limit of $W(k+r)/k^{3/5}$ at fixed $r$. For large $k$ the first extra tile fits **before** the half-unit mark, since $s(k^2+1)-k\to0$. At the other end the jump $D(k+1)/k^{3/5}$ tends to zero.

**Half a unit.** At $r=1/2$ the grid alone wastes $k+1/4$ units of area. The second term in the minimum is smaller for large $k$. Its coefficient $2A(1/2)^{2/5}$ gives the first row of the table.

**One extra tile.** Set $r=c k^{-2/5}$ with $c>0$ fixed. The two terms balance to leading order at $c=A$. For $c>A$, the [extra count](wasted-space.md#just-above-an-integer) grows as $P(k+r)-k^2\sim 2(c-A)k^{3/5}$. For $c<A$, the error could hide a gain of one tile. A separate [exact count](../SquarePacking/WastedSpace/Transition.lean#L80) shows that $P(k+r)=k^2$ for all sufficiently large $k$.

**Just below an integer.** The largest count that fits strictly below $k+1$ is $(k+1)^2-D(k+1)$. Once that many tiles fit, $P(x)$ stays constant until $x$ reaches $k+1$. Thus $\lim_{x\uparrow k+1}W(x)=D(k+1)$ and $W(k+1)=0$. The [jump](grid-deficiency.md#the-jump-in-wasted-space) has order $k^{3/8}$, so it fits entirely within the $o(k^{3/5})$ error. Finding its coefficient requires a [separate argument](grid-deficiency.md#the-limiting-grid-deficiency).

#### Adding squares to a grid

Fix the count $n$ and find the first side $x$ where $P(x)\ge n$. Write $\rho=\lceil\sqrt n\rceil-\sqrt n$ for the gap from the area bound to its ceiling. As $n\to\infty$, the [formula for every count](adding-squares.md#one-formula-for-every-count) gives

```math
s(n)=\sqrt n+A\rho^{2/5}n^{-1/5}+o(n^{-1/5}).
```

Four orientations give the same expansion. At $n=k^2+1$, $\rho\to1$ and $\sqrt n-k\sim1/(2k)$, so the correction term accounts for almost the entire increase. For all sufficiently large $k$, this is the [unique largest jump](adding-squares.md#the-largest-jump) in $s(n)$ from $k^2$ to $(k+1)^2$ tiles. [Lean for all counts](../SquarePacking/WastedSpace/Row.lean#L39) · [Jump comparison](../SquarePacking/WastedSpace/Row.lean#L54)

- For $m\ge1$ with $m=o(k)$, [adding $m$ tiles](adding-squares.md) gives the same leading [gap above the area bound](adding-squares.md#the-sharp-coefficient-for-sublinear-counts), $s(k^2+m)-\sqrt{k^2+m}\sim A k^{-2/5}$.
- <a id="the-uniform-additive-gap"></a>For $1\le m\le k$, the [uniform estimate](adding-squares.md#the-uniform-additive-gap) gives $s(k^2+m)=k+m/(2k)+\Theta(k^{-2/5})$. Three orientations attain this order. The [starting-grid limit](adding-squares.md#the-starting-grid-for-linear-additions) gives the sharp constant for linear additions.
- <a id="explicit-gains-below-three-fifths"></a>[Tilted rows](adding-squares.md#tilted-rows-below-three-fifths) fit $\lfloor k/4\rfloor$ extra tiles strictly below side $k+3/5$ from $k=46$, $\lfloor k/2\rfloor$ from $165$ and $k$ from $6095$. See also the [starting grids](adding-squares.md#explicit-constructions) and [one tilt for all large grids](adding-squares.md#one-tilt-for-all-large-grids). [Lean + computation](verification.md#tilted-rows)

#### The cost of shrinking a perfectly tiled square

The [grid deficiency](grid-deficiency.md) $c^\ast(k)=D(k)-1$ is the largest number of tiles we can remove while still forcing side $k$.

- <a id="deficiency-coefficients"></a>For sufficiently large $k$, [the lower bound alone](grid-deficiency.md#the-limiting-grid-deficiency) shows that deleting $\lfloor21k^{3/8}\rfloor$ tiles still forces side $k$. [Hosono’s upper bound](verification.md#the-limiting-grid-deficiency) shows that deleting $\lfloor22k^{3/8}\rfloor$ permits a smaller square.
- <a id="approaching-an-integer-from-below"></a>[Throughout the half unit below an integer](wasted-space.md#approaching-an-integer-from-below), $W(k-\delta)\gtrsim k^{3/8}$ uniformly for large $k$ and $0<\delta\le1/2$.
- <a id="an-explicit-deletion-bound-for-every-grid"></a>For every $k\ge2$, the [explicit bound](grid-deficiency.md#an-explicit-deletion-bound-for-every-grid) gives $c^\ast(k)\ge\lfloor(2k/23)^{3/8}\rfloor$. [Partial Lean](../SquarePacking/Deficiency/Effective/Bound.lean#L104) · [Geometric argument, cited input and checks](verification.md#effective-deficiency)
- <a id="twelve-steps-and-a-reusable-corner"></a>A [reusable corner](grid-deficiency.md#twelve-steps-and-a-reusable-corner) turns four small packings into bounds on the increase over consecutive grid sizes. In 22 steps the threshold can increase by at most 19. [Lean](../SquarePacking/Deficiency/Steps/Envelope.lean#L113) + [computation](verification.md#twelve-steps)

#### When do fixed deletions stop helping?

Let $K(d)$ be the least integer $K$ with $K^2>d$ such that $s(k^2-d)=k$ for every $k\ge K$. For $d\ge1$, put $m=K(d)$. The [last failure](grid-deficiency.md#the-last-failure) occurs at $m-1$, so $D(m-1)\le d<D(m)$. Applying the grid limit on both sides gives the [inverse threshold](grid-deficiency.md#growth-and-limits-of-the-starting-side) as $d\to\infty$ without assuming that $D$ is monotone.

```math
K(d)\sim\left(\frac{18^{3/8}d}{64}\right)^{8/3}
=\frac{9}{32768}d^{8/3}.
```

The lower bound on $D$ alone gives $\limsup_{d\to\infty}K(d)/d^{8/3}\le9/32768$ [in Lean](../SquarePacking/Deficiency/SharpLimit/Bounds.lean#L38). The [full asymptotic](../SquarePacking/Deficiency/SharpLimit.lean#L42) also uses [Hosono’s cited upper bound](verification.md#the-limiting-grid-deficiency) on grid deficiency.

With the same upper estimate, Lean proves that the [ratio](../SquarePacking/Deficiency/SharpLimit.lean#L53) $K(d+1)/K(d)$ tends to one as the [deletion count](grid-deficiency.md#fixed-deletion-thresholds) grows. The [mean of the scaled gaps](grid-deficiency.md#gaps-between-starting-sides) $(K(d+1)-K(d))/d^{5/3}$ tends to $3/4096$. [Lean proof of the mean](../SquarePacking/Deficiency/SharpLimit.lean#L59) · [Paper](../papers/fixed-deletion-thresholds-in-square-packing.pdf)

### Orientations and tilt

At side $k+r$ with **fixed** $0<r<1$, the [sharp waste formula](wasted-space.md#where-does-the-sharp-coefficient-come-from) is $W(k+r)\sim 2A(1-r)^{2/5}k^{3/5}$. How many angles does a packing need to attain it? Count angles modulo a quarter turn and write $W^{(j)}$ and $s^{(j)}$ for minimum waste and minimum side with at most $j$ orientations.

- **Three orientations attain the order.** An upright grid and [two tilted directions](orientations.md#how-the-third-orientation-helps) give waste of order $k^{3/5}$. At half-integers they eventually come [within 3.46% of the minimum](orientations.md#how-close-can-three-orientations-get). A [strict gap](orientations.md#three-orientation-gap) persists even if the angles vary with $k$. For some $\delta_r>0$ and all sufficiently large $k$, $W^{(3)}(k+r)\ge(1+\delta_r)W(k+r)$.
- **Four orientations attain the coefficient.** A [fourth orientation](orientations.md#a-four-orientation-upper-bound) lets the rows on opposite sides tilt differently. This gives $W^{(4)}(k+r)\sim W(k+r)$, a gain of $\Theta_r(k^{3/5})$ tiles over three orientations.
- **Exact optima.** For all sufficiently large $n$, [two orientations suffice](orientations.md#noninteger-optima) exactly when the minimum side is an integer. In symbols, $s^{(2)}(n)=s(n)\iff s(n)\in\mathbb Z$.

For [strict compression](orientations.md#strict-compression), three orientations require $\Theta(k^{2/5})$ deletions. Four suffice for $\Theta(k^{3/8})$. See [orientations and tilt](orientations.md) for the full comparison and bounds on [how many tiles must turn](orientations.md#how-many-tiles-must-turn).

**Lean** · [Three-orientation gap](../SquarePacking/WastedSpace/SharpWaste/Gap/Strict.lean#L156) · [Four-orientation coefficient](../SquarePacking/WastedSpace.lean#L105) · [Exact optima](../SquarePacking/WastedSpace/NonintegerOptima/Optimal.lean#L49) · [Compression proofs](orientations.md#verification)

#### Covering measures

A [covering measure](covering-measures.md) gives every allowed tile mass at least one. The [minimum covering mass](covering-measures.md#the-dual-packing) equals the supremum of fractional packing weights.

How many angles must we test to keep this mass within $C$ of the board area? For sufficiently large fixed $C$, the [shortest common list](covering-measures.md#how-many-angles-must-a-common-list-contain) through side $N$ has $\Theta_C(\log\log N)$ nonzero orientations, for integer or real sides. [Restricted angles](covering-measures.md#restricted-angles) give sharp savings at fixed offsets below integers.

**Partial Lean.** Lean proves the lower bound on list length. The matching construction uses weighted estimates from the [paper](../papers/bounded-savings-for-square-covering-measures.pdf). [Proofs and inputs](verification.md#covering-measures)

<a id="finite-bounds-and-local-optimality"></a>

### Finite square packings

Look up [bounds by tile count](finite-square-packing.md#results-by-count), [thresholds by grid size](grid-deficiency.md#values-and-bounds-by-grid-size) or [selected constructions](finite-square-packing.md#selected-constructions). The [proof of $s(280)=17$](finite-square-packing.md#nine-deletions-from-a-square-grid) settles **every count from 280 to 289**. Any 280 tiles already require side 17, and all 289 fit in the grid. [Lean](../SquarePacking/Finite/NineDeletions.lean#L72) + [computation](verification.md#nine-deletions)

| Deletions from a grid | When do the remaining tiles still need side $k$? | Proof and inputs |
| --- | --- | --- |
| [One](#minimum-side-lengths-from-the-strip-measure) | $s(k^2-1)=k$ for $k\ge2$. | [Lean](../SquarePacking/StripMeasure.lean#L71) |
| <a id="six-deletions-from-a-square-grid"></a>[Six](finite-square-packing.md#six-deletions-from-a-square-grid) | $s(k^2-6)=k$ for $k\ge6$. | [Reports](grid-deficiency.md#reported-equalities) at 6–8, [Lean](../SquarePacking/Finite/SixDeletions.lean#L55) + [computation](verification.md#six-deletions) from 9 |
| <a id="seven-deletions-from-a-square-grid"></a>[Seven](finite-square-packing.md#seven-deletions-from-a-square-grid) | $s(k^2-7)=k$ for $k\ge10$. | [Report at 10](https://github.com/jlevy/squares/issues/1486), [Lean](../SquarePacking/Finite/SevenDeletions.lean#L77) + [computation](verification.md#seven-deletions) at 11–14, [cited results](grid-deficiency.md#guarantees-for-larger-grids) from 15 |
| <a id="eight-deletions-from-a-square-grid"></a>[Eight](finite-square-packing.md#eight-deletions-from-a-square-grid) | $s(k^2-8)=k$ for $k\ge13$. | [Lean](../SquarePacking/Finite/EightDeletions.lean#L190) + [computation](verification.md#eight-deletions) at 17–21, [cited results](finite-square-packing.md#combined-range) at 13–16 and from 22 |
| [Nine](finite-square-packing.md#nine-deletions-from-a-square-grid) | $s(k^2-9)=k$ for $k\ge17$. | [Lean](../SquarePacking/Finite/NineDeletions.lean#L91) + [computation](verification.md#nine-deletions) at 17–26, [cited results](projects.md#nine-and-ten-deletions) from 27 |
| [Ten](projects.md#nine-and-ten-deletions) | $s(k^2-10)=k$ for $k\ge40$. | [Lean deduction](../SquarePacking/Deficiency/Thresholds/Deletions.lean#L60) from [three cited inputs](projects.md#nine-and-ten-deletions) |

<a id="lower-bounds-for-43-and-58-squares"></a>The [grid table](grid-deficiency.md#reported-equalities) gives the bounds available without each report. Independent local certificates include [shortened boards for 43 and 58](finite-square-packing.md#lower-bounds-for-43-and-58-squares) and [the strict bound $s(93)>9.975$](finite-square-packing.md#seven-deletions-from-a-square-grid).

#### Half-integer sides and small waste

| Bound | Result |
| --- | --- |
| <a id="how-little-can-half-a-unit-cost"></a>[Sharp half-integer minimum](wasted-space.md#how-little-can-half-a-unit-cost) | $`\min_{k\in\mathbb Z,\,k\ge6} W(k+1/2)=25/4`$, attained at $k=6$ with $P(6.5)=36$. |
| [Increasing the side](wasted-space.md#half-integer-rectangles) | $s(k^2+k-5)>L+1/(84L)$ for $L=k+1/2$, $k\ge16$. |
| <a id="fifteen-strict-side-bounds"></a>[Strict side bounds](finite-square-packing.md#fifteen-strict-side-bounds) | $s(k^2+k-6)>k+7/16$ for $7\le k\le10$, and $W(9.9)\ge6.01$. |
| <a id="when-can-a-packing-beat-the-grid"></a>[Beating the grid](wasted-space.md#when-can-a-packing-beat-the-grid) | For $k=\lfloor x\rfloor$ with $6\le k\le20$ or $k\ge610$, $W(x)\le5$ exactly when $x^2\le k^2+5$. The grid stays optimal through $x^2=k^2+6$. |

The [minimum](../SquarePacking/Finite/HalfIntegers.lean#L68), [side gain](../SquarePacking/Finite/Patches.lean#L150) and [strict bounds](../SquarePacking/Finite/Endpoints.lean#L98) use Lean + [computation](verification.md#finite-squares-and-half-integer-rectangles) and the [planar Brunn–Minkowski inequality](../SquarePacking/Finite/Patches/Triangle.lean#L83). The grid comparison uses [finite and cited bounds](../SquarePacking/Finite/GridIntervals.lean#L63) through side 20 and the [five-unit argument](verification.md#five-units-above-the-area-bound) from side 610.

### General bounds by tile count

For a count $n$ outside the finite table, start with $k=\lfloor\sqrt n\rfloor$. The [combined calculator](../verification/external/interpolation/README.md#calculate-a-lower-bound) compares several lower bounds.

| Method | Bound on the minimum side | Proof and inputs |
| --- | --- | --- |
| [Three-term lower bound](finite-square-packing.md#a-three-term-lower-bound) | For $n\ge36$, $s(n)\ge\min\lbrace k+1,\sqrt{n+5},4+\sqrt{n-8k+16}\rbrace$. For nonsquare $n\ge49$ this improves [T-180](https://squaremath.org/result/t-180.html) except at the last three counts before a square, where both bounds are exact. | [Partial Lean](../SquarePacking/Finite/Simple.lean#L100) · [Geometry, checks and T-180 inputs](verification.md#three-term-bound) |
| [Tapered interpolation](finite-square-packing.md#tapered-interpolation) | One periodic cover gives an affine lower bound on $s(n)$ over an interval of counts. [Iteration](../verification/external/interpolation/README.md) improves the certified side. | [Partial Lean](../SquarePacking/Finite/Interpolation.lean#L48) · [Cover geometry and checks](verification.md#tapered-interpolation) |
| [Five-unit bound](finite-square-packing.md#five-units-above-the-area-bound) | Write $n=k^2+m$, $1\le m\le2k$. For $k\ge610$, either $s(n)=k+1$ or $s(n)^2\ge n+5$. For $k\ge21$ it suffices that $m\ge124$ or $266m>123k$. | [Partial Lean](../SquarePacking/Finite/FiveUnits.lean#L90) · [Flux estimates, checks and cited bounds](verification.md#five-units-above-the-area-bound) |
| [Growing correction](finite-square-packing.md#a-growing-area-correction) | For nonsquare $n$ with $k\ge1024$, a packing below side $k+1$ wastes strictly more than $(k/14)^{3/8}$ units of area. | [Partial Lean](../SquarePacking/Finite/Growth.lean#L78) · [Chord and Fourier estimates, checks](verification.md#a-growing-area-correction) |
| [Strip measure](#minimum-side-lengths-from-the-strip-measure) | For nonsquare $n\ge8$, $s(n)\ge\tfrac12+\sqrt{n-k+\tfrac14}>\sqrt n$. | [Lean](../SquarePacking/StripMeasure.lean#L19) |
| [Upper bounds for every tile count](goebel-packings.md#bounds-for-every-tile-count) | For $n\ge1$, $s(n)-\sqrt n\le\min(3/(2\sqrt n)^{1/3},1000/n^{1/5})$. The gap is [strictly below $1/2$](goebel-packings.md#less-than-half-a-unit-above-the-area-bound) for $n\ge1948$, even with two orientations. | Lean for [two](../SquarePacking/Finite/Goebel/Upper.lean#L64) and [three orientations](../SquarePacking/Finite/Goebel/Upper.lean#L162). The [cutoff at 1,948](../SquarePacking/Finite/Goebel/HalfUnit.lean#L31) also uses [finite layouts](verification.md#smaller-göbel-packings). |

## Göbel packings

[Göbel’s staircases and strips](goebel-packings.md) combine upright tiles with diamonds turned through $45^\circ$. A staircase can [resist local compression](#local-optimality-of-staircase-packings) even when a [different arrangement](#global-improvements-of-göbel-packings) fits in a smaller square.

### Global improvements of Göbel packings

**Every Göbel staircase, standard strip and longer strip with more than 586 tiles admits a strictly smaller packing**, including after any number of upright extensions. [Two orientations suffice](goebel-packings.md#when-can-these-packings-be-improved) above 1,311 tiles. For 1,309 tiles the four staircases resist small perturbations, yet a different arrangement reduces the side from $19+25/\sqrt2$ to **36.651401**.

![The four-staircase Göbel packing of 1,309 squares and a smaller packing built from two blocks and two upright grids.](assets/goebel-1309.svg)

The two coloured blocks on the right gain six and seven tiles over their integer grids. The resulting bound extends to $s(m^2+13)\le m+0.651401$ for every integer $m\ge36$. For unextended four-staircase packings the [saving in side length](goebel-packings.md#the-half-unit-saving) tends to $1/2$ as the side grows.

The [Göbel results page](goebel-packings.md) includes [24 comparisons](goebel-packings.md#individual-upper-bounds), the [one-tilt packing of 1,544 squares](goebel-packings.md#1544-squares-with-one-tilt) and the [38 counts left by the test](goebel-packings.md#which-counts-remain).

[Paper](../papers/smaller-squares-for-goebel-packings.pdf) · [LaTeX](../papers/smaller-squares-for-goebel-packings.tex) · [Lean](../SquarePacking/Finite/Goebel/Cutoffs.lean#L116) + [computation](goebel-packings.md#verification)

**At 688**, a [certified packing](../verification/external/goebel/README.md#the-unrestricted-packing-at-688) reduces the side from $14+9\sqrt2$ to $26.72688784323165700301$. Every strict improvement must [vacate at least three of the 108 specified cells](goebel-packings.md#changing-the-outer-layer) on the staircase fronts and central rim. With all 108 cells retained, the maximum on a smaller board lies between 668 and 672. For the [staircase family](goebel-packings.md#changing-the-outer-layer) the loss is $(4-2\sqrt2)b+O(1)$, where $b$ is the side of the tilted array.

[Lean constructs 668 tiles](../SquarePacking/Finite/Goebel/Ring.lean#L43). The [upper bound of 672](../SquarePacking/Finite/Goebel/Ring.lean#L115) and the [vacancy bound](../SquarePacking/Finite/Goebel/Ring.lean#L170) are **partially formalized**. The [paper](../papers/changing-the-outer-layer-of-a-goebel-square.pdf) supplies the [mark coverage and area arguments](verification.md#changing-the-outer-layer).

### Local optimality of staircase packings

In [Göbel’s packing of 65 squares](https://squaremath.org/cases/65.html), keep just thirteen tiles. Four at each end constrain two vertices, and the segment joining the vertices must cross five tilted squares through opposite sides. These requirements force side at least $5+5/\sqrt2$ even if the other 52 tiles are removed. Each retained center may move by up to $1/25$ and each orientation by up to $2^\circ$. The container may translate freely.

More generally, let $a,b$ be positive integers with $a-1<b/\sqrt2<a+1$. The four corner staircases and a central tilted grid give

```math
N=2a(a+1)+b^2,\qquad S=a+1+b/\sqrt2.
```

Except for $(a,b)=(1,2)$, a choice of $2a+b$ tiles prevents a local decrease of $S$ with the same tolerances. Adding $j$ top and right layers extends the obstruction to $2a+b+2j$ tiles at side $S+j$. In particular fifteen tiles suffice for the 82-square arrangement.

The 65-square arrangement still allows a row to slide. This result concerns a neighborhood of the given packing and does not determine $s(65)$ or $s(82)$. In the exceptional eight-square case a continuous motion reduces the side from $2+\sqrt2$ to $3$.

[Paper and diagram](../papers/thirteen-squares-that-prevent-compression.pdf) · [LaTeX source](../papers/thirteen-squares-that-prevent-compression.tex) · [Lean obstruction](../SquarePacking/Finite/Goebel.lean#L163) · [Coordinate and motion checks](verification.md#planar-geometry)

## Rectangle packing

**Shortening either side.** On a positive integer $a\times b$ grid, let $D_{\mathrm{rect}}(a,b)$ be the fewest deletions that permit at least one side to decrease while neither grows. The [sharp rectangle theorem](grid-deficiency.md#rectangle-deficiency) holds uniformly as the shorter side $m=\min(a,b)$ tends to infinity.

```math
D_{\mathrm{rect}}(a,b)\sim\frac{32}{18^{3/8}}m^{3/8}.
```

One threshold on $m$ works for every aspect ratio. On a square this is [half the asymptotic cost of shrinking both sides](grid-deficiency.md#shrinking-one-side-of-a-square). The [lower bound](../SquarePacking/Deficiency/Rectangle/Directional.lean#L43) is proved in Lean. The [uniform limit](../SquarePacking/Deficiency/Rectangle/Uniform.lean#L34) uses [Hosono’s right band](verification.md#the-right-band-estimate). [Paper and construction diagram](../papers/sharp-grid-deficiency-in-rectangles.pdf#page=2) · [Lean examples](lean.md#rectangle-deficiency)

**Other rectangle counts.** For real sides $a,b>0$, write $W(a,b)$ for the minimum uncovered area on the closed rectangle. When **both** sides must decrease, $\nu(a,b)$ is the largest feasible count. On an integer square this gives $k^2-\nu(k,k)=D(k)$. Below, $\lVert t\rVert$ is the distance to the nearest integer and $\Delta(t)=t+1-\lceil t\rceil$ is the distance to the preceding integer, so $\Delta(k)=1$ at integers.

| Setting | Result | Proof and inputs |
| --- | --- | --- |
| [Narrow rectangles](#narrow-rectangles) | At width $1\le W<2$ the minimum height is known for every count. For odd counts an upright stack or a row of diamonds with upright ends is optimal. For even counts of four or more, one strictly convex minimization suffices. | [Lean](../SquarePacking/Finite/Narrow.lean#L30) + [computation](verification.md#narrow-rectangles) |
| [Real side lengths](wasted-space.md#why-the-distance-to-an-integer-appears) | Put $p=\max(a\lVert b\rVert,b\lVert a\rVert)$. Then $W(a,b)\gtrsim\min(p,p^{3/5})$ for all $a,b>0$. In a square $p=x\lVert x\rVert$. | [Lean](../SquarePacking/WastedSpace.lean#L22) |
| <a id="half-integer-rectangles"></a>[Half-integer rectangles](wasted-space.md#half-integer-rectangles) | For $k,\ell\ge12$, $W(k+1/2,\ell+1/2)$ is at least $25/4$ for equal parity and $23/4$ for opposite parity. For $k,\ell\ge16$ the latter improves to $27/4$. | [Lean + computation](verification.md#finite-squares-and-half-integer-rectangles) with Brunn–Minkowski |
| [Narrowing the width](grid-deficiency.md#shortening-the-width) | For each $c<32/18^{3/8}$, shortening the width of an $n\times k$ grid costs more than $ck^{3/8}$ deletions for all sufficiently large $k$ and every $n\ge1$. The matching limit holds from the [band width](grid-deficiency.md#one-band-for-an-upper-bound) onward. | [All sizes](../SquarePacking/Deficiency/Rectangle.lean#L24) · [Sharp Lean lower bound](../SquarePacking/Deficiency/Rectangle/Directional.lean#L22) · [Limit with the band estimate](verification.md#sharp-rectangle-deficiency) |
| [Which side shrinks first?](grid-deficiency.md#what-changes-as-the-rectangle-gets-longer) | For fixed $\delta>0$, if $a\ge(1+\delta)b$ and $b$ is sufficiently large, only the longer side can shrink at the first successful count. At fixed height the cost eventually stabilizes as the width grows. | [Lean + cited band](verification.md#one-sided-square-deficiency) for the longer side · [Lean](../SquarePacking/Deficiency/Rectangle.lean#L117) for fixed height |
| [Shrinking both sides](wasted-space.md#two-sided-rectangle-waste) | For $T=\max(b\Delta(a),a\Delta(b))$, the loss satisfies $ab-\nu(a,b)\gtrsim\min(T,T^{3/8})$ for all $a,b>0$. For sufficiently large sides, $\nu(a,b)<ab-\Delta(a)-\Delta(b)$. | [Lean](../SquarePacking/WastedSpace/TwoSided.lean#L107) · [Sum bound](../SquarePacking/WastedSpace/TwoSided.lean#L202) |
| [Explicit strip bound](#minimum-side-lengths-from-the-strip-measure) | For $a\ge2$ and $b\ge3$, $\nu(a,b)<ab-\Delta(a)$. For $a,b\ge3$ the loss exceeds $\max(\Delta(a),\Delta(b))$. | [Lean](../SquarePacking/StripMeasure/Rectangle.lean#L70) |
| [Integer grids](finite-square-packing.md#six-deletions-from-a-square-grid) | Shrinking both sides of an integer $a\times b$ grid with $a,b\ge14$ requires at least seven deletions. | [Lean](../SquarePacking/Finite/SixDeletions.lean#L21) + [computation](verification.md#six-deletions) |

### Narrow rectangles

How far can a row of unit squares be shortened if each square can turn independently? Let $H_n(W)$ be the least height of a **closed** rectangle of width $1\le W<2$ containing $n$ squares. For one or two squares the answer is $n$. For $n\ge3$ there are two candidates, an upright stack and a row that alternates between the walls.

![Two optimal packings in width 1.91, shown sideways. The seven-square row has five diamonds and the six-square row has four squares tilted by 42.23 degrees.](assets/narrow-strips.svg)

**Odd counts.** The tilted row has upright ends and $n-2$ diamonds. Each additional diamond costs $2\sqrt{2}-W$ in height.

```math
H_n(W)=\min\left(n,\,4-W+(n-2)(2\sqrt{2}-W)\right).
```

**Even counts.** Let $x$ be the tangent of the tilt angle, with $0 < x \le 1$. Write $z=x+1/x$. The tilted row has height

```math
B_n(x)=2+(2-W)x+(n-2)\left(\sqrt{z^2+2z}-\frac{Wz}{2}\right).
```

Compare its least height with the upright stack.

```math
H_n(W)=\min\left(n,\,\min_{0 < x \le 1} B_n(x)\right).
```

The function $B_n$ is strictly convex with a unique minimizing slope in $(0,1)$. The odd formula uses $B_n(1)$. At width $1.91$, for example, seven squares need height about $6.68214$, while six need about $5.75936$. In both drawings the orange segments mark two consecutive separating lines.

Lean proves [uniqueness of the minimizing slope](../SquarePacking/Finite/Narrow/Minimum.lean#L113). When the optimum beats the upright stack, the [manuscript](../papers/unit-squares-in-strips-of-width-below-two.pdf) proves uniqueness of the packing up to reflections and relabelling in Section 7.

**Why parity matters.** Following [Evan Daniel’s separating-line method](https://evand.github.io/square-packing/rect/), order the tiles along the center line and charge each tile for its two neighboring separators. Replacing each absolute slope $t$ by the smaller of $t$ and $1/t$ gives a sequence that starts and ends at zero. Its total variation is at least twice its maximum. This gives the lower bound for even counts. With an odd number of interior squares, an alternating sum also constrains the two ends and forces the diamond bound.

**When does the stack lose?** A height below $n$ is possible exactly when $W>W_n$. For odd $n$, $W_n=2\sqrt{2}-1+(3-2\sqrt{2})/(n-1)$. For even $n$, minimize the width solving $B_n(x)=n$ over $0 < x \le 1$. The first four thresholds, starting at $n=3$, are approximately $1.914214$, $1.881649$, $1.871320$ and $1.861097$.

**Open rectangles.** A finite packing in an open rectangle fits in a strictly smaller closed rectangle. For integers $L\ge3$ the maximum count in an open $2\times L$ rectangle is

```math
2+\left\lfloor\frac{(L-2)(1+\sqrt{2})}{2}\right\rfloor.
```

For example, the open $2\times7$ rectangle holds eight squares. Closing the boundary permits two full columns and hence fourteen squares.

[Paper](../papers/unit-squares-in-strips-of-width-below-two.pdf) · [Height and capacity theorems](../SquarePacking/Finite/Narrow.lean) · [Constructions](../SquarePacking/Finite/Narrow/Construction.lean) · [Verification and scope](verification.md#narrow-rectangles)

### Minimum side lengths from the strip measure

```math
s(k^2-1)=k \qquad (k\ge2).
```

In an $a\times b$ rectangle with $a\ge2$ and $b\ge3$, count ordinary area between heights $1$ and $b-1$, and half the length along each of those lines. At heights $4/5$ and $b-4/5$, give mass $1/2$ to each point with integer abscissa strictly between $0$ and $a$.

![A 4-by-4 square with a yellow band between heights 1 and 3. Two navy lines have line density one half. Six marked points at heights 4/5 and 16/5 each have mass one half.](assets/strip-measure.svg)

This square has total mass $8+4+3=15$. If 15 unit squares fit in a smaller square, we could enlarge the entire packing slightly within the $4\times4$ square. Each of the 15 disjoint enlarged interiors would have mass greater than one, exceeding the available mass. The grid attains $s(15)=4$. The general rectangle count also gives the [lower bound for nonsquare counts](#general-bounds-by-tile-count). A separate center argument handles $s(3)=2$.

The paper also gives a counterexample to Nagamochi’s original scoring assertion. Shrinking the contact square about its center removes a boundary point of weight $1/2$ and leaves [score at most $242551/250000$](../SquarePacking/StripMeasure/Contact.lean). Shrinking about a vertex instead retains the point on an edge different from the two cut by $y=1$. The [coordinate checks](../verification/external/planar/README.md#the-contact-square) distinguish the two configurations. The strip estimate has an independent proof. [Lean](../SquarePacking/StripMeasure/Contact.lean) + [computation](verification.md#planar-geometry)

The [two-sided waste estimate](wasted-space.md#two-sided-rectangle-waste) proves Nagamochi’s sum bound for all sufficiently large real sides, without the scoring assertion. It gives no explicit cutoff for the sum bound.

[Paper](../papers/strip-measure.pdf) · [arXiv](https://arxiv.org/abs/2609.37410) · [Strip measure](../SquarePacking/StripMeasure/Measure.lean#L29) · [Rectangle theorem](../SquarePacking/StripMeasure/Rectangle.lean#L70) · [Related covering measures](related-problems.md#covering-measures)

## Other arguments under review

The following estimates come from earlier working arguments for $0<\delta\le1/2$. Here $E$ denotes the uncovered area. The [sharp one-tile theorem](adding-squares.md#the-first-extra-square) has a separate proof.

| Question | Proposed estimate | Argument |
| --- | --- | --- |
| Enlarging one side | $W(a,k+\delta)\gtrsim\min(a\delta,a^{3/5})$ for $a>0$ | Count complete crossings with their sign and control the errors along the paths. |
| A second argument for extra tiles | $`m\lesssim\sqrt\delta\,E^2`$ if $k^2+m$ tiles fit at side $k+\delta$ with waste $E$ and $m\ge1$ | Average translated lattices with unequal exclusion widths in the two coordinates. |
| Keeping one side integral | $m\lesssim\delta E^2$ if $ab+m$ tiles fit in $a\times(b+\delta)$ with $a,b,m$ positive integers and $E=a\delta-m$ | Use the same lattice argument with one unrestricted coordinate. |

For $\delta=o(k^{-2/5})$, the signed crossing argument gives proposed bounds between $(1-o(1))k\delta$ and $(2+o(1))k\delta$. Complete normal crossings shorten the displacement by a factor $\cos\theta$, while gaps lengthen it. This distinction disappears when one only measures distance to the nearest integer.

For one extra tile, the proposed lattice estimate would give the weaker lower bound $\delta\gtrsim k^{-4/5}$. It also predicts $W(k+\delta)\sim2k\delta$ for $\delta=o(k^{-2/3})$.

[Proof for the first extra tile](adding-squares.md#the-first-extra-square) · [Rotated lattice repairs](related-problems.md#repairing-a-rotated-lattice)

<a id="lean-coverage"></a>

## Verification

```lean
import SquarePacking
```

The [packing model](../SquarePacking/Geometry/Basic.lean#L29) defines [containment and disjointness](../SquarePacking/Geometry/Basic.lean#L163) and [minimum waste](../SquarePacking/Geometry/Basic.lean#L255). The [threshold definitions](../SquarePacking/Deficiency/Basic.lean#L152) distinguish the final deletion count that forces side $k$ from the first that allows compression. The Lean name for $\lVert x\rVert$ is `SquarePacking.integerDistance`.

The [local Göbel bound](../SquarePacking/Finite/Goebel.lean) and [rigidity at equality](../SquarePacking/Finite/Goebel/Rigidity.lean) use only the hypotheses on the selected tiles. Lean also proves the [counts and continuity](../SquarePacking/Finite/Goebel/Motion.lean). [Exact coordinate checks](../verification/external/planar/README.md#göbel-packings) verify the full construction, the selected rows and columns, the sliding row and the eight-square motion.

For the [global improvements](goebel-packings.md#verification), the [finite checker](../verification/external/goebel/README.md) verifies rational layouts and comparisons below side 100. Lean proves the [1,309-square assembly from two blocks](../SquarePacking/Finite/Goebel/Composition.lean) and derives the [common cutoffs](../SquarePacking/Finite/Goebel/Cutoffs.lean#L116) and [standard-strip cutoffs](../SquarePacking/Finite/Goebel/Strips.lean#L92) from the finite inputs. The [strict improvement from side 100](../SquarePacking/Finite/Goebel/Comparison.lean), [half-unit limit](../SquarePacking/Finite/Goebel/Savings.lean) and [bounds for every tile count](../SquarePacking/Finite/Goebel/Upper.lean) are proved entirely in Lean.

| Formal result | Lean declarations and proofs |
| --- | --- |
| [Wasted space](wasted-space.md#verification) | [Half-integer coefficient](../SquarePacking/WastedSpace.lean#L136) · [Fixed fractional part](../SquarePacking/WastedSpace.lean#L127) · [Uniform formula](../SquarePacking/WastedSpace/Row.lean#L20) · [Half-integer order](../SquarePacking/WastedSpace.lean#L81) · [Real rectangles](../SquarePacking/WastedSpace.lean#L22) · [Sharp minimum](../SquarePacking/Finite/HalfIntegers.lean#L68) · [Below integers](../SquarePacking/WastedSpace/BelowInteger.lean#L147) · [Finite inputs](verification.md#finite-squares-and-half-integer-rectangles) |
| [Finite square packings](finite-square-packing.md#verification) | [Six deletions](../SquarePacking/Finite/SixDeletions.lean) · [43 and 58](../SquarePacking/Finite/SixDeletions/Shortened.lean) · [Seven deletions](../SquarePacking/Finite/SevenDeletions.lean) · [Eight deletions](../SquarePacking/Finite/EightDeletions.lean) |
| Strict thresholds and grid comparison | [Local endpoints](../SquarePacking/Finite/Endpoints.lean#L94) · [Small rows](../SquarePacking/Finite/GridIntervals.lean#L63) · [Large rows](../SquarePacking/Finite/GridIntervals.lean#L87) |
| Exact heights in narrow rectangles | [Odd counts](../SquarePacking/Finite/Narrow.lean#L52) · [Even counts](../SquarePacking/Finite/Narrow.lean#L67) · [Open capacity](../SquarePacking/Finite/Narrow.lean#L145) · [External tile bounds](../verification/external/narrow/README.md) |
| Göbel packings | [General theorem](../SquarePacking/Finite/Goebel.lean#L163) · [Layers](../SquarePacking/Finite/Goebel.lean#L176) · [Thirteen tiles](../SquarePacking/Finite/Goebel.lean#L186) · [Outer layer](../SquarePacking/Finite/Goebel/Ring.lean) |
| Grid deficiency | [Sharp lower bound](../SquarePacking/Deficiency/WallSequence.lean#L66) · [Limit with cited upper bound](verification.md#the-limiting-grid-deficiency) · [Sharp order](../SquarePacking/Deficiency/Asymptotics.lean#L33) · [Lower bound](../SquarePacking/Deficiency.lean#L23) · [Matching construction](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78) · [Left limit](../SquarePacking/Deficiency.lean#L32) · [Limit points](../SquarePacking/Deficiency/Asymptotics.lean#L58) · [Coefficients, explicit bounds and increments](grid-deficiency.md#verification) |
| [Rectangle deficiency](grid-deficiency.md#rectangle-deficiency) | [Uniform order and fixed height](../SquarePacking/Deficiency/Rectangle.lean#L64) · [Sharp lower bound](../SquarePacking/Deficiency/Rectangle/Directional.lean#L22) · [Limits with the band estimate](verification.md#sharp-rectangle-deficiency) · [Ratios on squares with both inputs](verification.md#one-sided-square-deficiency) |
| Fixed deletions | [Threshold asymptotic with cited upper bound](../SquarePacking/Deficiency/SharpLimit.lean#L42) · [Order of $K$](../SquarePacking/Deficiency/Thresholds/Growth.lean#L127) · [Equivalent limits](../SquarePacking/Deficiency/Thresholds/Limits.lean#L124) · [Gaps and jumps](grid-deficiency.md#gaps-between-starting-sides) |
| Deletion upper bound $O(k^{2/5})$ using Evan Daniel’s formalization of Ryu’s staircase | [cStar_isBigO_two_fifths](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L37) · [Source and attribution](../vendor/evand/README.md) |
| Strip measure and rectangle bounds | [Total mass](../SquarePacking/StripMeasure/Measure.lean#L52) · [Mass of one enlarged tile](../SquarePacking/StripMeasure/Measure.lean#L77) · [One direction](../SquarePacking/StripMeasure/Rectangle.lean#L70) · [Both directions](../SquarePacking/StripMeasure/Rectangle.lean#L91) |
| Minimum sides | [minimumSide_lower](../SquarePacking/StripMeasure.lean#L18) · [minimumSide_sq_sub_one](../SquarePacking/StripMeasure.lean#L71) · [Three squares](../SquarePacking/StripMeasure/SmallBox.lean#L89) |
| [Adding squares to a grid](adding-squares.md#verification) | [First extra tile](../SquarePacking/WastedSpace/Transition.lean#L102) · [Every count](../SquarePacking/WastedSpace/Row.lean#L39) · [Largest jump](../SquarePacking/WastedSpace/Row.lean#L54) · [Uniform gap](../SquarePacking/Finite/UniformGap.lean#L156) · [One fixed tilt](../SquarePacking/Finite/Goebel/FixedTilt.lean#L37) · [Tilted rows and starting grids](verification.md#tilted-rows) |

[Ryu’s construction](https://doi.org/10.5281/zenodo.23278927) gives the matching $3/8$ upper exponent for deletions. The [four-orientation construction](grid-deficiency.md#the-cost-of-shrinking-a-perfectly-tiled-square) attains that order in Lean. The [full waste profiles below integers](wasted-space.md#estimates-under-review) and the lattice discrepancy estimates still have manuscript-only steps.
