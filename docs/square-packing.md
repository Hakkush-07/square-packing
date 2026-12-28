# Packing unit squares

[All results](../README.md#results) · [Notation](notation.md) · [Theorems](#theorems) · [Grid deficiency](grid-deficiency.md) · [Wasted space](wasted-space.md) · [Orientations and tilt](orientations.md) · [Related problems](related-problems.md) · [Verification](#verification) · [Reproduce the proofs](verification.md)

A square of integer side $k$ holds exactly $k^2$ unit squares. How much area must go unused if we add half a unit to the side? How many tiles must we remove before the side can shrink at all?

Tiles may rotate and translate independently. Their interiors must be disjoint, and their boundaries may touch. Write $P(x)$ for the maximum number of tiles in a square of side $x$, $W(a,b)$ for the least uncovered area in an $a\times b$ rectangle, $W(x)=W(x,x)=x^2-P(x)$, and $s(n)$ for the least square side that holds $n$ tiles. Let $c^\ast(k)$ be the largest number of deletions that still force side $k$. Then $D(k)=c^\ast(k)+1$ is the first count that permits a smaller square.

Write $s^{(j)}(n)$ and $W^{(j)}(x)$ for the minimum side and minimum waste with at most $j$ orientations. For more on these restrictions, see [orientations and tilt](orientations.md). That page also gives [the exact criterion for two orientations at large counts](orientations.md#noninteger-optima) and [inclination counts for unrestricted packings](orientations.md#how-many-tiles-must-turn).

## Theorems

### Growth and compression

Write $\lVert x\rVert$ for distance to the nearest integer and $p=\max(a\lVert b\rVert,b\lVert a\rVert)$. The signs $\lesssim$ and $\gtrsim$ allow constant factors. A subscript permits dependence on that parameter.

| Question | Result |
| --- | --- |
| <a id="the-cost-of-half-a-unit-in-square-packing"></a>[Half-integer sides](wasted-space.md#the-cost-of-half-a-unit-in-square-packing) | $W(k+1/2)=\Theta(k^{3/5})$. More generally $W(k+r)=\Theta_r(k^{3/5})$ for each fixed $0<r<1$. |
| [Three or four orientations?](orientations.md#three-orientation-gap) | At $L=k+r$ with fixed $0<r<1$, four orientations are necessary and sufficient for the sharp waste coefficient. A fourth orientation gains $\Theta_r(L^{3/5})$ tiles. |
| [The whole row](wasted-space.md#one-formula-across-the-row) | Uniformly for $0\le r\le1$, $W(k+r)=\min\lbrace 2kr,2A(1-r)^{2/5}k^{3/5}\rbrace+o(k^{3/5})$ with $A=\frac{10}{3}3^{2/5}$. |
| [Real rectangles](wasted-space.md#why-the-distance-to-an-integer-appears) | $W(a,b)\gtrsim\min(p,p^{3/5})$ for all $a,b>0$. In a square $p=x\lVert x\rVert$. |
| [Grid deficiency](grid-deficiency.md) | $c^\ast(k)=\Theta(k^{3/8})$. For every integer $k\ge1$, $\lim_{x\uparrow k}W(x)=D(k)$ and $W(k)=0$. |
| [Covering measures](covering-measures.md) | The minimum cover cost equals the supremum of fractional packing weights. For sufficiently large fixed $C$, the shortest common list keeping savings at most $C$ through side $N$ has $\Theta_C(\log\log N)$ nonzero orientations, for integer or real sides. [Restricting the angles](covering-measures.md#restricted-angles) gives sharp savings at fixed offsets below integers. |
| [Fixed deletions](grid-deficiency.md#growth-and-limits-of-the-starting-side) | The least side from which $d$ deletions never help satisfies $K(d)=\Theta(d^{8/3})$. The sequence $K(d)/d^{8/3}$ converges if and only if $D(k)/k^{3/8}$ does. |
| [Narrowing one side](grid-deficiency.md#the-cost-of-shrinking-a-perfectly-tiled-square) | If $N$ unit squares fit in width strictly below $a$ at height $b$, then $ab-N\gtrsim b^{3/8}$ for positive integers $a,b$. |
| <a id="approaching-an-integer-from-below"></a>[A shortfall of at most half a unit](wasted-space.md#approaching-an-integer-from-below) | $W(k-\delta)\gtrsim k^{3/8}$ uniformly for large integers $k$ and $0<\delta\le1/2$. |
| [Minimum side for every count](adding-squares.md#one-formula-for-every-count) | With $\rho=\lceil\sqrt n\rceil-\sqrt n$, $s(n)=\sqrt n+A\rho^{2/5}n^{-1/5}+o(n^{-1/5})$. Four orientations attain the same leading correction. |
| [Adding tiles to the grid](adding-squares.md) | Uniformly for $1\le m\le k$, $s(k^2+m)=k+m/(2k)+\Theta(k^{-2/5})$. Three orientations attain this order. |
| [Tilted rows](adding-squares.md#tilted-rows-below-three-fifths) | Strictly below side $k+3/5$, the grid gains $\lfloor k/4\rfloor$ squares from $k=46$, $\lfloor k/2\rfloor$ from $165$ and $k$ from $6095$. |
| [Upper bounds for every tile count](goebel-packings.md#bounds-for-every-tile-count) | For $n\ge1$, $s(n)-\sqrt n\le\min(3/(2\sqrt n)^{1/3},1000/n^{1/5})$. The gap is [strictly below $1/2$](goebel-packings.md#less-than-half-a-unit-above-the-area-bound) for $n\ge1948$, even with two orientations. |

[Wasted space](wasted-space.md) explains why the half-integer exponent is $3/5$, how the three-orientation construction attains it and [what is known just below an integer](wasted-space.md#approaching-an-integer-from-below).

### Finite bounds and local optimality

Look up [exact values and bounds by tile count](finite-square-packing.md#results-by-count) or browse [selected constructions](finite-square-packing.md#selected-constructions). For a fixed grid, the [deficiency table](grid-deficiency.md#values-and-bounds-by-grid-size) compares the counts that fit below side $k$ with those that force side $k$.

| Question | Result |
| --- | --- |
| <a id="how-little-can-half-a-unit-cost"></a>[Sharp half-integer minimum](wasted-space.md#how-little-can-half-a-unit-cost) | $`\min_{k\in\mathbb Z,\,k\ge6} W(k+1/2)=25/4`$, attained at $k=6$ with $P(6.5)=36$. |
| <a id="half-integer-rectangles"></a>[Half-integer rectangles](wasted-space.md#half-integer-rectangles) | For $k,\ell\ge12$, $W(k+1/2,\ell+1/2)$ is at least $25/4$ for equal parity and $23/4$ for opposite parity. For $k,\ell\ge16$ the latter improves to $27/4$. |
| [Increasing the side](wasted-space.md#half-integer-rectangles) | $s(k^2+k-5)>L+1/(84L)$ for $L=k+1/2$, $k\ge16$. |
| <a id="when-can-a-packing-beat-the-grid"></a>[Beating the grid](wasted-space.md#when-can-a-packing-beat-the-grid) | For $k=\lfloor x\rfloor$ with $6\le k\le20$ or $k\ge610$, $W(x)\le5$ exactly when $x^2\le k^2+5$. The grid stays optimal through $x^2=k^2+6$. |
| [Three-term lower bound](finite-square-packing.md#a-three-term-lower-bound) | For every $n\ge36$ and $k=\lfloor\sqrt n\rfloor$, $s(n)\ge\min\lbrace k+1,\sqrt{n+5},4+\sqrt{n-8k+16}\rbrace$. It improves [T-180](https://squaremath.org/result/t-180.html) wherever that formula falls short of the grid cap. |
| [Tapered interpolation](finite-square-packing.md#tapered-interpolation) | One periodic cover gives an affine bound on $s(n)$ over an interval of counts. Each iteration increases the certified side. [Calculator](../verification/external/interpolation/README.md) |
| [Five-unit bound](finite-square-packing.md#five-units-above-the-area-bound) | For $n=k^2+m$ with $1\le m\le2k$, either $s(n)=k+1$ or $s(n)^2\ge n+5$ whenever $k\ge610$. For $k\ge21$ it suffices that $m\ge124$ or $266m>123k$. |
| [Growing correction](finite-square-packing.md#a-growing-area-correction) | For the same counts with $k\ge1024$, a packing below side $k+1$ wastes strictly more than $(k/14)^{3/8}$ units of area. [Combined calculator](../verification/external/interpolation/README.md#calculate-a-lower-bound) |
| <a id="fifteen-strict-side-bounds"></a>[Strict side bounds](finite-square-packing.md#fifteen-strict-side-bounds) | $s(k^2+k-6)>k+7/16$ for $7\le k\le10$, and $W(9.9)\ge6.01$. |
| [Narrow rectangles](#narrow-rectangles) | Exact minimum height for every tile count at width $1\le W<2$. For odd counts an upright stack or a row of diamonds with upright ends is optimal. Even counts require one strictly convex minimization. |
| [Göbel packings](#local-optimality-of-staircase-packings) | Thirteen specified tiles in the 65-square arrangement already prevent local compression below $5+5/\sqrt2$. The obstruction extends to a family and to added layers. |
| [Smaller packings](#global-improvements-of-göbel-packings) | Every Göbel staircase, standard strip and longer strip admits a strict improvement above 586 tiles, including extensions. Two orientations suffice above 1,311. |
| [Changing the outer layer](goebel-packings.md#changing-the-outer-layer) | With 108 specified cells of the 688-square staircase retained, the maximum on a smaller board lies between 668 and 672. For the family the loss is $(4-2\sqrt2)b+O(1)$, where $b$ is the original tilted array side. |
| <a id="six-deletions-from-a-square-grid"></a>[Six deletions](finite-square-packing.md#six-deletions-from-a-square-grid) | $s(k^2-6)=k$ for every integer $k\ge9$. Shrinking both sides of an integer $a\times b$ grid with $a,b\ge14$ requires at least seven deletions. |
| <a id="lower-bounds-for-43-and-58-squares"></a>[43 and 58 squares](finite-square-packing.md#lower-bounds-for-43-and-58-squares) | $6.944\le s(43)\le7$ and $7.9804\le s(58)\le8$. |
| <a id="seven-deletions-from-a-square-grid"></a>[Seven deletions](finite-square-packing.md#seven-deletions-from-a-square-grid) | $s(k^2-7)=k$ for $11\le k\le14$. Strict lower bounds for $7\le k\le10$ include $s(93)>9.975$. |
| <a id="eight-deletions-from-a-square-grid"></a>[Eight deletions](finite-square-packing.md#eight-deletions-from-a-square-grid) | $s(k^2-8)=k$ for $k\ge16$, combining the five cases $17\le k\le21$ with cited results. |
| [One deletion](#minimum-side-lengths-from-the-strip-measure) | $s(k^2-1)=k$ for every integer $k\ge2$. |
| Nonsquare counts | $s(N)\ge\tfrac12+\sqrt{N-\lfloor\sqrt N\rfloor+\tfrac14}>\sqrt N$ for nonsquare integers $N\ge8$. |
| Shrinking both sides | For $a\ge2$, $b\ge3$, a packing in width $<a$ and height $<b$ has $N<a(b-1)+\lceil a\rceil-1$. If $a,b\ge3$ the bound with $a,b$ interchanged also applies. |

## The cost of shrinking a perfectly tiled square

[Grid deficiency](grid-deficiency.md) measures how many deletions let the remaining tiles fit in a smaller square. It connects the [jump in waste](grid-deficiency.md#the-jump-in-wasted-space) at every integer to the [number of orientations](orientations.md#strict-compression) needed to shrink a grid efficiently.

- <a id="deficiency-coefficients"></a>[Coefficients and limit points](grid-deficiency.md#deficiency-coefficients) describe the possible behavior of $D(k)/k^{3/8}$.
- [Starting sides](grid-deficiency.md#fixed-deletion-thresholds) connect results for different deletion counts. [Large relative jumps](grid-deficiency.md#gaps-between-starting-sides) occur at most logarithmically often.
- <a id="an-explicit-deletion-bound-for-every-grid"></a>[An explicit bound](grid-deficiency.md#an-explicit-deletion-bound-for-every-grid) gives a deletion count for every $k\ge2$.
- <a id="twelve-steps-and-a-reusable-corner"></a>[A reusable corner](grid-deficiency.md#twelve-steps-and-a-reusable-corner) turns four small packings into bounds on the increase over consecutive grid sizes. In 22 steps the threshold can increase by at most 19.

## Minimum side lengths from the strip measure

```math
s(k^2-1)=k \qquad (k\ge2).
```

In an $a\times b$ rectangle with $a\ge2$ and $b\ge3$, count ordinary area between heights $1$ and $b-1$, and half the length along each of those lines. At heights $4/5$ and $b-4/5$, give mass $1/2$ to each point with integer abscissa strictly between $0$ and $a$.

![A 4-by-4 square with a yellow band between heights 1 and 3. Two navy lines have line density one half. Six marked points at heights 4/5 and 16/5 each have mass one half.](assets/strip-measure.svg)

This square has total mass $8+4+3=15$. If 15 unit squares fit in a smaller square, we could enlarge the entire packing slightly within the $4\times4$ square. Each of the 15 disjoint enlarged interiors would have mass greater than one, exceeding the available mass. The grid attains $s(15)=4$. The general rectangle count gives both square results in the table, with a separate center argument for $s(3)=2$.

The paper also gives a counterexample to Nagamochi’s original scoring assertion. Shrinking the contact square about its center removes a boundary point of weight $1/2$ and leaves [score at most $242551/250000$](../SquarePacking/StripMeasure/Contact.lean). Shrinking about a vertex instead retains the point on an edge different from the two cut by $y=1$. The [coordinate checks](../verification/external/planar/README.md#the-contact-square) distinguish the two configurations. The counterexample leaves Nagamochi’s rectangle bound undecided. The strip estimate above has an independent proof.

[Paper](../papers/strip-measure.pdf) · [arXiv](https://arxiv.org/abs/2609.37410) · [Strip measure](../SquarePacking/StripMeasure/Measure.lean#L29) · [Rectangle theorem](../SquarePacking/StripMeasure/Rectangle.lean#L69) · [Related covering measures](related-problems.md#covering-measures)

## Narrow rectangles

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

**Why parity matters.** Following [Evan Daniel’s separating-line method](https://evand.github.io/square-packing/rect/), order the tiles along the center line and charge each tile for its two neighboring separators. Replacing each absolute slope $t$ by the smaller of $t$ and $1/t$ gives a sequence that starts and ends at zero. Its total variation is at least twice its maximum. This gives the lower bound for even counts. With an odd number of interior squares, an alternating sum also constrains the two ends and forces the diamond bound.

**When does the stack lose?** A height below $n$ is possible exactly when $W>W_n$. For odd $n$, $W_n=2\sqrt{2}-1+(3-2\sqrt{2})/(n-1)$. For even $n$, minimize the width solving $B_n(x)=n$ over $0 < x \le 1$. The first four thresholds, starting at $n=3$, are approximately $1.914214$, $1.881649$, $1.871320$ and $1.861097$.

**Open rectangles.** A finite packing in an open rectangle fits in a strictly smaller closed rectangle. For integers $L\ge3$ the maximum count in an open $2\times L$ rectangle is

```math
2+\left\lfloor\frac{(L-2)(1+\sqrt{2})}{2}\right\rfloor.
```

For example, the open $2\times7$ rectangle holds eight squares. Closing the boundary permits two full columns and hence fourteen squares.

[Paper](../papers/unit-squares-in-strips-of-width-below-two.pdf) · [Height and capacity theorems](../SquarePacking/Finite/Narrow.lean) · [Constructions](../SquarePacking/Finite/Narrow/Construction.lean) · [Verification and scope](verification.md#narrow-rectangles)

## Local optimality of staircase packings

In [Göbel’s packing of 65 squares](https://squaremath.org/cases/65.html), keep just thirteen tiles. Four at each end constrain two vertices, and the segment joining the vertices must cross five tilted squares through opposite sides. These requirements force side at least $5+5/\sqrt2$ even if the other 52 tiles are removed. Each retained center may move by up to $1/25$ and each orientation by up to $2^\circ$. The container may translate freely.

More generally, let $a,b$ be positive integers with $a-1<b/\sqrt2<a+1$. The four corner staircases and a central tilted grid give

```math
N=2a(a+1)+b^2,\qquad S=a+1+b/\sqrt2.
```

Except for $(a,b)=(1,2)$, a choice of $2a+b$ tiles prevents a local decrease of $S$ with the same tolerances. Adding $j$ top and right layers extends the obstruction to $2a+b+2j$ tiles at side $S+j$. In particular fifteen tiles suffice for the 82-square arrangement.

The 65-square arrangement still allows a row to slide. This result concerns a neighborhood of the given packing and does not determine $s(65)$ or $s(82)$. In the exceptional eight-square case a continuous motion reduces the side from $2+\sqrt2$ to $3$.

[Paper and diagram](../papers/thirteen-squares-that-prevent-compression.pdf) · [LaTeX source](../papers/thirteen-squares-that-prevent-compression.tex) · [Lean proof](../SquarePacking/Finite/Goebel.lean#L163)

## Global improvements of Göbel packings

**Every Göbel staircase, standard strip and longer strip with more than 586 tiles admits a strictly smaller packing**, including after any number of upright extensions. For 1,309 tiles the four staircases resist small perturbations, yet a different arrangement reduces the side from $19+25/\sqrt2$ to **36.651401**.

![The four-staircase Göbel packing of 1,309 squares and a smaller packing built from two blocks and two upright grids.](assets/goebel-1309.svg)

The two coloured blocks on the right gain six and seven tiles over their integer grids. The resulting bound extends to $s(m^2+13)\le m+0.651401$ for every integer $m\ge36$. For unextended four-staircase packings the [saving in side length](goebel-packings.md#the-half-unit-saving) tends to $1/2$ as the side grows.

The [Göbel results page](goebel-packings.md) includes [24 comparisons](goebel-packings.md#individual-upper-bounds), the [one-tilt packing of 1,544 squares](goebel-packings.md#1544-squares-with-one-tilt) and the [38 counts left by the test](goebel-packings.md#which-counts-remain).

[Paper](../papers/smaller-squares-for-goebel-packings.pdf) · [LaTeX](../papers/smaller-squares-for-goebel-packings.tex) · [Verification status](goebel-packings.md#verification)

**At 688**, a [certified packing](../verification/external/goebel/README.md#the-unrestricted-packing-at-688) reduces the side from $14+9\sqrt2$ to $26.72688784323165700301$. Every strict improvement must [vacate at least three of the 108 specified cells](goebel-packings.md#changing-the-outer-layer) on the staircase fronts and central rim. [Paper](../papers/changing-the-outer-layer-of-a-goebel-square.pdf) · [Verification status](verification.md#changing-the-outer-layer)

## Adding squares to a grid

[The first extra square](adding-squares.md#the-first-extra-square) requires a side increase asymptotic to $\frac{10}{3}3^{2/5}k^{-2/5}$ above $k$. For positive $m=o(k)$ the [gap above $\sqrt{k^2+m}$](adding-squares.md#the-sharp-coefficient-for-sublinear-counts) has the same asymptotic. The [formula for every count](adding-squares.md#one-formula-for-every-count) shows that this first step is eventually the unique largest jump in its row. The [starting-grid limit](adding-squares.md#the-starting-grid-for-linear-additions) gives the sharp constant for linear additions.

- <a id="the-uniform-additive-gap"></a>[The uniform additive gap](adding-squares.md#the-uniform-additive-gap) measures the extra side beyond $\sqrt{k^2+m}$, even when the area of the $m$ new tiles accounts for most of the increase.
- <a id="explicit-gains-below-three-fifths"></a>[Explicit constructions](adding-squares.md#explicit-constructions) give starting grids for one extra square, a quarter row, a half row and a full row. The [common-tilt theorem](adding-squares.md#one-tilt-for-all-large-grids) allows a single angle for every sufficiently large grid.

### Other arguments under review

The following estimates come from earlier working arguments for $0<\delta\le1/2$. Here $E$ denotes the uncovered area. The [sharp one-tile theorem](adding-squares.md#the-first-extra-square) has a separate proof.

| Question | Proposed estimate | Argument |
| --- | --- | --- |
| Enlarging one side | $W(a,k+\delta)\gtrsim\min(a\delta,a^{3/5})$ for $a>0$ | Count complete crossings with their sign and control the errors along the paths. |
| A second argument for extra tiles | $`m\lesssim\sqrt\delta\,E^2`$ if $k^2+m$ tiles fit at side $k+\delta$ with waste $E$ and $m\ge1$ | Average translated lattices with unequal exclusion widths in the two coordinates. |
| Keeping one side integral | $m\lesssim\delta E^2$ if $ab+m$ tiles fit in $a\times(b+\delta)$ with $a,b,m$ positive integers and $E=a\delta-m$ | Use the same lattice argument with one unrestricted coordinate. |

For $\delta=o(k^{-2/5})$, the signed crossing argument gives proposed bounds between $(1-o(1))k\delta$ and $(2+o(1))k\delta$. Complete normal crossings shorten the displacement by a factor $\cos\theta$, while gaps lengthen it. This distinction disappears when one only measures distance to the nearest integer.

The lattice argument gives the one-tile exponent $-4/5$ independently of the Fourier estimate. It also predicts $W(k+\delta)\sim2k\delta$ for $\delta=o(k^{-2/3})$.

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
| [Wasted space](wasted-space.md#verification) | [Half-integer order](../SquarePacking/WastedSpace.lean#L81) · [Real rectangles](../SquarePacking/WastedSpace.lean#L22) · [Sharp minimum](../SquarePacking/Finite/HalfIntegers.lean#L68) · [Below integers](../SquarePacking/WastedSpace/BelowInteger.lean#L126) · [Finite inputs](verification.md#finite-squares-and-half-integer-rectangles) |
| [Finite square packings](finite-square-packing.md#verification) | [Six deletions](../SquarePacking/Finite/SixDeletions.lean) · [43 and 58](../SquarePacking/Finite/SixDeletions/Shortened.lean) · [Seven deletions](../SquarePacking/Finite/SevenDeletions.lean) · [Eight deletions](../SquarePacking/Finite/EightDeletions.lean) |
| Strict thresholds and grid comparison | [Local endpoints](../SquarePacking/Finite/Endpoints.lean#L94) · [Small rows](../SquarePacking/Finite/GridIntervals.lean#L63) · [Large rows](../SquarePacking/Finite/GridIntervals.lean#L87) |
| Exact heights in narrow rectangles | [Odd counts](../SquarePacking/Finite/Narrow.lean#L52) · [Even counts](../SquarePacking/Finite/Narrow.lean#L67) · [Open capacity](../SquarePacking/Finite/Narrow.lean#L145) · [External tile bounds](../verification/external/narrow/README.md) |
| Göbel packings | [General theorem](../SquarePacking/Finite/Goebel.lean#L163) · [Layers](../SquarePacking/Finite/Goebel.lean#L176) · [Thirteen tiles](../SquarePacking/Finite/Goebel.lean#L186) · [Outer layer](../SquarePacking/Finite/Goebel/Ring.lean) |
| Grid deficiency | [Sharp order](../SquarePacking/Deficiency/Asymptotics.lean#L33) · [Lower bound](../SquarePacking/Deficiency.lean#L23) · [Matching construction](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78) · [Left limit](../SquarePacking/Deficiency.lean#L32) · [Limit points](../SquarePacking/Deficiency/Asymptotics.lean#L58) · [Coefficients, explicit bounds and increments](grid-deficiency.md#verification) |
| Fixed deletions | [Order of $K$](../SquarePacking/Deficiency/Thresholds/Growth.lean#L127) · [Equivalent limits](../SquarePacking/Deficiency/Thresholds/Limits.lean#L124) · [Gaps and jumps](grid-deficiency.md#gaps-between-starting-sides) |
| Deletion upper bound $O(k^{2/5})$ using Evan Daniel’s formalization of Ryu’s staircase | [cStar_isBigO_two_fifths](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L53) · [Source and attribution](../vendor/evand/README.md) |
| Strip measure and rectangle bounds | [Total mass](../SquarePacking/StripMeasure/Measure.lean#L52) · [Mass of one enlarged tile](../SquarePacking/StripMeasure/Measure.lean#L77) · [One direction](../SquarePacking/StripMeasure/Rectangle.lean#L69) · [Both directions](../SquarePacking/StripMeasure/Rectangle.lean#L90) |
| Minimum sides | [minimumSide_lower](../SquarePacking/StripMeasure.lean#L18) · [minimumSide_sq_sub_one](../SquarePacking/StripMeasure.lean#L71) · [Three squares](../SquarePacking/StripMeasure/SmallBox.lean#L89) |
| [Adding squares to a grid](adding-squares.md#verification) | [First extra tile](../SquarePacking/WastedSpace/Transition.lean#L102) · [Every count](../SquarePacking/WastedSpace/Row.lean#L39) · [Largest jump](../SquarePacking/WastedSpace/Row.lean#L54) · [Uniform gap](../SquarePacking/Finite/UniformGap.lean#L156) · [One fixed tilt](../SquarePacking/Finite/Goebel/FixedTilt.lean#L37) · [Tilted rows and starting grids](verification.md#tilted-rows) |

[Ryu’s construction](https://doi.org/10.5281/zenodo.23278927) gives the matching $3/8$ upper exponent for deletions. The [four-orientation construction](grid-deficiency.md#the-cost-of-shrinking-a-perfectly-tiled-square) attains that order in Lean. The [full waste profiles below integers](wasted-space.md#estimates-under-review) and the lattice discrepancy estimates still have manuscript-only steps.
