# Packing unit squares

[All results](../README.md#results) · [Theorems](#theorems) · [Proof guide](../docs/wasted-space.md) · [Orientations and tilt](orientations.md) · [Related problems](related-problems.md) · [Verification](#verification) · [Reproduce the proofs](../docs/verification.md)

A square of integer side $k$ holds exactly $k^2$ unit squares. How much area must go unused if we add half a unit to the side? How many tiles must we remove before the side can shrink at all?

Tiles may rotate and translate independently. Their interiors must be disjoint, and their boundaries may touch. Write $P(x)$ for the maximum number of tiles in a square of side $x$, $W(a,b)$ for the least uncovered area in an $a\times b$ rectangle, $W(x)=W(x,x)=x^2-P(x)$, and $s(n)$ for the least square side that holds $n$ tiles. Let $c^\ast(k)$ be the largest number of deletions that still force side $k$. Then $D(k)=c^\ast(k)+1$ is the first count that permits a smaller square.

Write $s_j(n)$ and $W_j(x)$ for the minimum side and minimum waste with at most $j$ orientations. For more on these restrictions, see [orientations and tilt](orientations.md). That page also gives [the exact criterion for two orientations at large counts](orientations.md#noninteger-optima) and [inclination counts for unrestricted packings](orientations.md#how-many-tiles-must-turn).

## Theorems

### Growth and compression

Write $\lVert x\rVert$ for distance to the nearest integer and $A=\max(a\lVert b\rVert,b\lVert a\rVert)$. The signs $\lesssim$ and $\gtrsim$ allow constant factors. A subscript permits dependence on that parameter.

| Question | Result |
| --- | --- |
| [Half-integer sides](#the-cost-of-half-a-unit-in-square-packing) | $W(k+1/2)=\Theta(k^{3/5})$. More generally $W(k+r)=\Theta_r(k^{3/5})$ for each fixed $0<r<1$. |
| Real rectangles | $W(a,b)\gtrsim\min(A,A^{3/5})$ for all $a,b>0$. In a square $A=x\lVert x\rVert$. |
| [Shrinking the grid](#the-cost-of-shrinking-a-perfectly-tiled-square) | $c^\ast(k)=\Theta(k^{3/8})$. For every integer $k\ge1$, $\lim_{x\uparrow k}W(x)=D(k)$ and $W(k)=0$. |
| [Deficiency coefficients](#deficiency-coefficients) | Working manuscripts give $\liminf D(k)/k^{3/8}\ge8.21721907$ and $D(k)\le(64/18^{3/8})k^{3/8}+O(k^{1/3})$. The limit points form an interval. |
| [Explicit deletion bound](#an-explicit-deletion-bound-for-every-grid) | $c^\ast(k)\ge\lfloor(2k/23)^{3/8}\rfloor$ for every $k\ge2$. The direct nine-deletion bound starts at $k=4030$. Partial Lean proof and exact scalar checks. |
| [Twelve steps](#twelve-steps-and-a-reusable-corner) | For every $k\ge1$, $c^\ast(k+r)-c^\ast(k)\le r$ from $r=12$, at most $r-1$ from $17$ and $r-2$ from $20$. |
| Narrowing one side | If $N$ unit squares fit in width strictly below $a$ at height $b$, then $ab-N\gtrsim b^{3/8}$ for positive integers $a,b$. |
| A shortfall of at most half a unit | $W(k-\delta)\gtrsim k^{3/8}$ uniformly for large integers $k$ and $0<\delta\le1/2$. |
| [Adding tiles to the grid](#adding-squares-to-a-grid) | Uniformly for $1\le m\le k$, $s(k^2+m)=k+m/(2k)+\Theta(k^{-2/5})$. Three orientations attain this order. |
| [Tilted rows](orientations.md#tilted-rows-below-three-fifths) | Strictly below side $k+3/5$, the grid gains $\lfloor k/4\rfloor$ squares from $k=46$, $\lfloor k/2\rfloor$ from $165$ and $k$ from $6095$. |
| [Upper bounds for every tile count](goebel-packings.md#bounds-for-every-tile-count) | For $n\ge1$, $s(n)-\sqrt n\le\min(3/(2\sqrt n)^{1/3},1000/n^{1/5})$. The gap is strictly below $1/2$ for $n\ge10000$. |

Bui and McClenagan proved the general upper bound on square waste. The [three-orientation construction](orientations.md#verification) gives a Lean proof of this bound and the matching upper bound for extra tiles. The deletion upper bound uses Ryu’s staircase. [Bui](https://arxiv.org/abs/2508.04603v2) · [McClenagan](https://arxiv.org/abs/2602.01484) · [Ryu](https://doi.org/10.5281/zenodo.23278927) · [Further estimates near an integer](#approaching-an-integer-from-below)

### Finite bounds and local optimality

| Question | Result |
| --- | --- |
| [Sharp half-integer minimum](#how-little-can-half-a-unit-cost) | $`\min_{k\in\mathbb Z,\,k\ge6} W(k+1/2)=25/4`$, attained at $k=6$ with $P(6.5)=36$. |
| [Half-integer rectangles](#half-integer-rectangles) | For $k,\ell\ge12$, $W(k+1/2,\ell+1/2)$ is at least $25/4$ for equal parity and $23/4$ for opposite parity. For $k,\ell\ge16$ the latter improves to $27/4$. |
| [Increasing the side](#half-integer-rectangles) | $s(k^2+k-5)>L+1/(84L)$ for $L=k+1/2$, $k\ge16$. |
| [Beating the grid](#when-can-a-packing-beat-the-grid) | For $6\le x<10$, $W(x)\le5$ exactly when $x\le\sqrt{\lfloor x\rfloor^2+5}$. In that range the grid is optimal. |
| [Strict side bounds](#fifteen-strict-side-bounds) | $s(k^2+k-6)>k+7/16$ for $7\le k\le10$, and $W(9.9)\ge6.01$. |
| [Narrow rectangles](#narrow-rectangles) | Exact minimum height for every tile count at width $1\le W<2$. For odd counts an upright stack or a row of diamonds with upright ends is optimal. Even counts require one strictly convex minimization. |
| [Göbel packings](#local-optimality-of-staircase-packings) | Thirteen specified tiles in the 65-square arrangement already prevent local compression below $5+5/\sqrt2$. The obstruction extends to a family and to added layers. |
| [Smaller packings](#global-improvements-of-göbel-packings) | Every Göbel staircase, standard strip and longer strip admits a strict improvement above 688 tiles, including extensions. Two orientations suffice above 1,311. |
| [Changing the outer layer](goebel-packings.md#changing-the-outer-layer) | With 108 specified cells of the 688-square staircase retained, the maximum on a smaller board lies between 668 and 672. For the family the loss is $(4-2\sqrt2)b+O(1)$, where $b$ is the original tilted array side. |
| [Six deletions](#six-deletions-from-a-square-grid) | $s(k^2-6)=k$ for every integer $k\ge9$. Shrinking both sides of an integer $a\times b$ grid with $a,b\ge14$ requires at least seven deletions. |
| [43 and 58 squares](#lower-bounds-for-43-and-58-squares) | $6.944\le s(43)\le7$ and $7.9804\le s(58)\le8$. |
| [Seven deletions](#seven-deletions-from-a-square-grid) | $s(k^2-7)=k$ for $11\le k\le14$. Strict lower bounds for $7\le k\le10$ include $s(93)>9.975$. |
| [Eight deletions](#eight-deletions-from-a-square-grid) | $s(k^2-8)=k$ for $k\ge16$, combining the five cases $17\le k\le21$ with cited results. |
| [One deletion](#minimum-side-lengths-from-the-strip-measure) | $s(k^2-1)=k$ for every integer $k\ge2$. |
| Nonsquare counts | $s(N)\ge\tfrac12+\sqrt{N-\lfloor\sqrt N\rfloor+\tfrac14}>\sqrt N$ for nonsquare integers $N\ge8$. |
| Shrinking both sides | For $a\ge2$, $b\ge3$, a packing in width $<a$ and height $<b$ has $N<a(b-1)+\lceil a\rceil-1$. If $a,b\ge3$ the bound with $a,b$ interchanged also applies. |

## The cost of half a unit in square packing

```math
W(k+\tfrac12)=\Theta(k^{3/5}).
```

Keeping the grid leaves $k+1/4$ units of area unused. Rearranging and tilting the tiles reduces that loss to order $k^{3/5}$. Half-integer sides still attain the worst-case order over all side lengths.

![A yellow square holds navy unit squares as the side increases from 2 to 4. The graph traces the rising waste and the drops when more tiles fit.](../docs/assets/packing-sweep.gif)

The moving dot leaves a small yellow square at each half-integer, $2.5$ and $3.5$. The last tilted arrangement is [Walter Trump’s packing of eleven squares](https://trump.de/square-packing/index.htm).

[Roth and Vaughan](https://doi.org/10.1016/0097-3165(78)90005-5) proved a lower bound of order $k^{1/2}$ on this sequence in 1978. [Chung and Graham’s Challenge 3](https://fanchung.ucsd.edu/wp/spacking.pdf#page=12) asks whether one can raise the exponent by a fixed $\varepsilon>0$. The lower bound here gives $\varepsilon=1/10$.

The proof tracks the two coordinates of the grid modulo one. A half-unit shift reverses the corresponding phase. Gaps and tilted squares must account for the change between opposite walls. The diagonal Fourier mode $e^{2\pi i(x+y)}$ measures the squared inclinations of nearly aligned tiles. For waste $E\ge1$, the sum of $\theta_Q^2$ over tiles with inclination at most $E^{-2/3}$ is $O(E^{5/3})$.

The [earlier proof](https://github.com/Hakkush-07/square-packing/tree/e12e5458523741d8fd8258ff3e1179d971898f19) used Fejér kernels and a four-copy construction at half-integers. The present proof uses one mode for all real rectangles. It retains the estimates for predicting the two phases and bounding their interaction.

[Paper](../papers/the-cost-of-half-a-unit-in-square-packing.pdf) · [LaTeX source](../papers/the-cost-of-half-a-unit-in-square-packing.tex) · [Proof overview](../docs/wasted-space.md) · [Matching bounds in Lean](../SquarePacking/WastedSpace.lean#L81)

## How little can half a unit cost?

```math
W(6.5)=\frac{25}{4}=\min_{k\in\mathbb Z,\,k\ge6} W(k+\tfrac12).
```

At side $6.5$ the ordinary $6\times6$ grid is optimal. No larger half-integer square wastes less. The starting point is sharp too. For $0\le k<6$ the grid alone leaves $k+1/4<25/4$.

The **computer-assisted proof** excludes the first count that would violate the bound. For integers $k\ge6$ the three formulations are equivalent.

```math
W(k+\tfrac12)\ge\frac{25}{4}
\quad\Longleftrightarrow\quad P(k+\tfrac12)\le k^2+k-6
\quad\Longleftrightarrow\quad s(k^2+k-5)>k+\tfrac12.
```

Give the board a nonnegative density such that every unit square in it captures mass at least one. Counting disjoint interiors bounds the number of tiles by the total mass. At $6.5$ the certificate has mass $36.99998999997$. Six individual measures handle $6\le k\le11$. The rest follow from one pattern repeated along the walls.

### Half-integer rectangles

The four corners supply a fixed saving. Each extra unit of wall has mass exactly equal to its area, so the saving persists as either side grows. A tile can meet at most two adjacent wall bands. This reduces every board to two local checks, one near a corner and one beside a periodic wall.

| Board sides $k+1/2,\ell+1/2$ | Saving in mass | Upper bound on tile count |
| --- | ---: | --- |
| $k,\ell\ge12$ | $5.2518716919$ | $k\ell+\lceil(k+\ell)/2\rceil-6$ |
| $k,\ell\ge16$ | $5.7503345627171875$ | $k\ell+\lfloor(k+\ell)/2\rfloor-6$ |

For a square, both savings force the same integer bound. The finer measure also tolerates a small enlargement. With $L=k+1/2$ and $k\ge16$, moving each tile separately back inside the original board gives

```math
s(k^2+k-5)>L+\frac1{84L}.
```

The paper’s appendix gives an independent argument by slicing. With waste $E$ on a square of side $L$, it proves $L\lVert L\rVert\le E+400E^2/\sqrt3$ without computation. This suffices for the same $25/4$ bound once $k\ge12750$. An independent [six-direction proof](../SquarePacking/WastedSpace/Slicing.lean) obtains both appendix inequalities using [local geometric checks](../verification/external/planar/README.md#six-slicing-directions).

[Paper](../papers/how-little-can-half-a-unit-cost.pdf) · [LaTeX source](../papers/how-little-can-half-a-unit-cost.tex) · [Exact minimum in Lean](../SquarePacking/Finite/HalfIntegers.lean#L68) · [External checks](../verification/external/square-packing/README.md)

## The cost of shrinking a perfectly tiled square

```math
c^\ast(k)=\Theta(k^{3/8}).
```

![Four tiles fade one by one from a 3-by-3 grid. The center tile turns and the four corner tiles slide inward as the boundary shrinks.](../docs/assets/shrinking-square.gif)

After three deletions, [the remaining six squares still need side three](https://doi.org/10.37236/1631). After the fourth, [five fit at side $2+1/\sqrt2$](https://erich-friedman.github.io/papers/squares/squares.html). Thus $c^\ast(3)=3$ and the jump in waste has size $D(3)=4$. In general the largest feasible count stabilizes just below $k$, so the uncovered area tends to $D(k)$ from the left.

A horizontal cut through opposite sides of a tile uses at least one unit of width. In width strictly below an integer $a$, at most $a-1$ such chords fit side by side. In an integer rectangle of height $b$, counting the missing width across heights and applying the same small-angle estimate gives $b\lesssim E^{8/3}$, where $E=ab-N$ counts the tiles missing from the original grid.

**Limiting the number of orientations.** With [at most three orientations](orientations.md#strict-compression), the deletion order increases to $k^{2/5}$. Four orientations suffice for the unrestricted order $k^{3/8}$.

[Paper](../papers/the-cost-of-shrinking-a-perfectly-tiled-square.pdf) · [LaTeX source](../papers/the-cost-of-shrinking-a-perfectly-tiled-square.tex) · [Lower bound](../SquarePacking/Deficiency.lean#L23) · [Left limit](../SquarePacking/Deficiency.lean#L32) · [Cubic consequences](cubic-asymptotics.md)

## Deficiency coefficients

Write $a_k=D(k)/k^{3/8}$. Replacing $D(k)$ by $c^\ast(k)$ subtracts $k^{-3/8}$ and leaves the limit points unchanged. Two working manuscripts give the following bounds.

```math
\left(\frac{54975581388800000}{2644666443}\right)^{1/8}
\le\liminf_{k\to\infty} a_k
\le\limsup_{k\to\infty} a_k
\le\frac{64}{18^{3/8}}.
```

**Lower bound.** The coefficient on the left is $8.21721907\ldots$. The proof follows horizontal and vertical trajectories separately, so a change of tilt is charged only once. Appendix P compares the tilts of two nearby trajectories by recovering the vertical grid phase at both ends. With this comparison even the elementary estimate $8.04368209\ldots$ gives

```math
s\left(k^2-\left\lfloor8k^{3/8}\right\rfloor\right)=k
\qquad\text{for all sufficiently large integers }k.
```

The finite recurrence sharpens the coefficient. Without Appendix P the elementary and recurrence bounds are $7.37608900\ldots$ and $7.53522311\ldots$ respectively. None gives an explicit starting grid.

[Separating the two directions in square packing](../papers/separating-the-two-directions-in-square-packing.pdf) · [LaTeX](../papers/separating-the-two-directions-in-square-packing.tex) · [Four proof variants and checks](../verification/external/coefficients/README.md#lower-bound)

**Middle-angle extension.** The [addendum](../papers/middle-angles-in-square-packing.pdf) proposes a stronger lower bound by charging twice as much for intermediate tilts. The key issue is whether a tile edge can pay for two different changes of tilt. The proof assigns each split to one endpoint of the full edge between its neighbors. Where a full edge itself carries the increased charge, alignment of the rows rules out those endpoint charges.

```math
\liminf_{k\to\infty}a_k\ge
\left(\frac{439804651110400000}{2644666443}\right)^{1/8}
=10.65641472\ldots
```

This extension would force side $k$ even after $\lfloor 10k^{3/8}\rfloor$ deletions for all sufficiently large $k$. The [finite accounting](../SquarePacking/Deficiency/Coefficients/Charging.lean#L49) and [numerical deduction](../SquarePacking/Deficiency/Coefficients/Middle.lean#L54) are proved in Lean. The [geometric assumptions](../verification/external/coefficients/README.md#middle-angles) remain under review. The earlier bound is independent of this extension.

**Upper bound.** [Hiroaki Hosono (wand125), Theorem 2](https://github.com/jlevy/squares/issues/1249) obtained the leading coefficient $64/18^{3/8}=21.649744958\ldots$ with error $O(k^{7/20})$, building on [Sungjoon Ryu’s construction](https://doi.org/10.5281/zenodo.23278927). Reversing the main tilt lets the two blocks meet directly. Varying the integer starting heights controls the accumulated rounding error along the walls. The proposed refinement is

```math
D(k)\le\frac{64}{18^{3/8}}k^{3/8}+O(k^{1/3}),
\qquad a_k\le\frac{64}{18^{3/8}}+O(k^{-1/24}).
```

The estimate is one-sided. Optimizing the three parameters of this family gives the displayed coefficient. Other constructions might do better.

**Limit points.** Joining two compressed squares loses at most one tile from the two connecting grids. Hence $D(m+n)\le D(m)+D(n)+1$ for $m,n\ge1$. Taking $n=1$ bounds each upward step of $a_k$ by $2/(k+1)^{3/8}$. First crossings therefore approach every value between the liminf and limsup. Whether the two endpoints agree remains open.

[Square packing just below an integer](../papers/square-packing-just-below-an-integer.pdf) · [LaTeX](../papers/square-packing-just-below-an-integer.tex) · [Block checks](../verification/external/coefficients/README.md#upper-bound)

**Verification.** Lean proves the [join](../SquarePacking/Deficiency/Coefficients/Join.lean#L56) and the [limit-point interval](../SquarePacking/Deficiency/Coefficients/Limits.lean#L45) given boundedness above from Ryu. The asymptotic bounds are [partially formalized](../docs/verification.md#deficiency-coefficients). The geometric comparisons, Appendix P and the asymptotic construction remain paper proofs.

## An explicit deletion bound for every grid

How much of a $k\times k$ grid can we remove while still forcing side $k$? The [asymptotic bound](#the-cost-of-shrinking-a-perfectly-tiled-square) gives the growth rate. The two-angle argument gives an explicit lower bound starting at $k=2$.

```math
c^\ast(k)\ge\left\lfloor(2k/23)^{3/8}\right\rfloor
\ge\left\lfloor\tfrac25 k^{3/8}\right\rfloor.
```

Equivalently, $s(k^2-d)=k$ whenever $23^3d^8\le (2k)^3$ for integers $k\ge2$ and $d\ge0$. The direct calculations sometimes give a smaller sufficient side.

| Deletions $d$ | First $k$ from the floor | Sufficient $k$ from the direct argument |
| --- | --- | --- |
| 9 | 4031 | 4030 |
| 10 | 5338 | 5300 |
| 11 | 6883 | 6800 |
| 12 | 8680 | 8400 |
| 13 | 10746 | 10500 |

**Why use two angles?** A horizontal line through a compressed packing loses at least one chord crossing opposite sides of a tile. The proof sets one tilt threshold for discarding lines and a second for estimating the remaining tilt energy. At nine deletions, comparing two disk radii around the same tile centers tightens the projection bound. Above 100 deletions a Fourier estimate controls the energy at all larger scales.

**Verification.** The [Lean proofs](../SquarePacking/Deficiency/Effective/Bound.lean) give the projection comparison, finite rate argument, scale comparison and final deduction. [Exact calculations](../verification/external/effective/README.md) check the scalar bounds. The geometric and analytic reductions from an arbitrary packing to these inequalities remain [paper proofs](../papers/two-angle-thresholds-for-square-deficiency.pdf). For two through eight deletions the deduction uses [asa.jp’s theorem after Poojan Vachharajani](https://github.com/jlevy/squares/issues/1399) for $k\ge24$. The first floor requiring two deletions occurs at $k=74$.

[Paper](../papers/two-angle-thresholds-for-square-deficiency.pdf) · [LaTeX source](../papers/two-angle-thresholds-for-square-deficiency.tex) · [Verification guide](../docs/verification.md#effective-deficiency)

## Twelve steps and a reusable corner

Let $M(k)$ be the largest number of tiles that fit strictly below side $k$. Then $D(k)=k^2-M(k)=c^\ast(k)+1$. For **every** pair of integers $k,r\ge1$,

```math
c^\ast(k+r)-c^\ast(k)\le F(r+1),
\qquad F(j)=\min_{1\le i\le j}\bigl(D(i)+j-i\bigr).
```

A packing strictly below side $t$ supplies an entry of this minimum as soon as $r\ge t-1$. The three constructions below need only be feasible.

| Interval length | Increase at most | Input |
| --- | --- | --- |
| $r\ge1$ | $r+1$ | $D(1)=1$ |
| $r\ge12$ | $r$ | [Joost de Winter, 157 squares](https://squaremath.org/cases/157.html) gives $D(13)\le12$ |
| $r\ge17$ | $r-1$ | [Evan Daniel, 308 squares](https://squaremath.org/cases/308.html) gives $D(18)\le16$ |
| $r\ge20$ | $r-2$ | [Sergio Fernández Rubio, 423 squares](https://squaremath.org/cases/423.html) gives $D(21)\le18$ |

In particular, every 17 consecutive steps contain a step at which $c^\ast$ stays the same or decreases. These lengths are sufficient and may admit improvements.

**How the construction works.** Removing at most one tile clears a half-by-one rectangle at a corner. A tilted column and a shifted upright tile let us add a border while leaving the same opening at the next side length. The initial deletion is paid only once. For $2\le t\le r$, extend the notched board from $t$ to $r$ and join it to the board of side $k$. For $t=r+1$, overlap the two boards in a unit square and remove at most one tile between them. The proof treats the initial side $k=1$ separately.

**The envelope is within one deletion.** For all $j\ge1$,

```math
F(j+1)=\min\lbrace D(j+1),F(j)+1\rbrace,
\qquad 0\le D(j)-F(j)\le1.
```

The gap is sharp since $F(2)=2$ and $D(2)=3$. The one-step inequality $c^\ast(k+1)\le c^\ast(k)+1$ for $k\ge2$ and monotonicity both remain open.

[Paper and diagrams](../papers/twelve-steps-and-a-reusable-corner.pdf) · [LaTeX source](../papers/twelve-steps-and-a-reusable-corner.tex) · [Lean proof](../SquarePacking/Deficiency/Steps/Envelope.lean) · [Geometry and rational certificates](../verification/external/steps/README.md)

## Six deletions from a square grid

```math
s(k^2-6)=k,\qquad c^\ast(k)\ge6,\qquad D(k)\ge7\quad(k\ge9).
```

Remove six squares, then let every remaining tile move and rotate. The packing still needs the original side length. The computer-assisted proof shows that at least seven deletions are necessary. The [seven-deletion results](#seven-deletions-from-a-square-grid) rule out seven as well at sides 11 through 14.

**The rectangle bound.** For integers $a,b\ge14$ a covering measure on $[0,a]\times[0,b]$ has mass $ab-6.258339660$ and gives every contained closed unit square mass at least one. If both dimensions shrink strictly, the tile centers can be dilated by a common factor above one. The resulting closed tiles are disjoint, so even line masses count at most once. The rectangle therefore holds at most $ab-7$ squares.

[Vachharajani](https://github.com/jlevy/squares/issues/1261) proved $s(190)=14$ and proposed extending the periodic walls. [De Winter](https://github.com/jlevy/squares/issues/1290) established the square cases from 10 to 31. The new argument removes exactly $0.000000582$ from each period of the wall, bringing its cost down to $5.8$, the least possible with the area patch starting at that depth. The saving then stays constant for rectangles of any aspect ratio. De Winter’s certificates supply sides 10–13.

**Side nine.** The first case is $s(75)=9$. Keeping the original corner weights through depth four would force any covering measure to cost at least $75.070849948$. The [side-nine certificate](../verification/external/six-deletions/README.md#side-nine) instead reoptimizes the entire board and combines line masses with directional selectors. Each selector pays a family of pairwise intersecting squares. Once the closed tiles are disjoint it can pay at most once. The two geometric checks use different thresholds. Even at the lower one, 75 tiles require $`74\,812\,500\,000`$ units of charge, more than the available $`74\,804\,053\,508`$.

The corner obstructions also apply at sides 6–8, where this argument leaves the packing questions open. The [six-face transfer](cubic-asymptotics.md#seven-deletions-from-a-cubic-grid) gives $s_3(k^3-7)=k$ for $k\ge9$.

[Paper](../papers/six-deletions-from-a-square-grid.pdf) · [LaTeX source](../papers/six-deletions-from-a-square-grid.tex) · [Lean theorems](../SquarePacking/Finite/SixDeletions.lean) · [Verification](../docs/verification.md#six-deletions)

### Lower bounds for 43 and 58 squares

How close do the two preceding six-deletion cases come to requiring the full grid? The certified intervals are

```math
\frac{868}{125}=6.944\le s(43)\le7,
\qquad
\frac{19951}{2500}=7.9804\le s(58)\le8.
```

Both lower bounds allow arbitrary rotations. The upper bounds come from deleting six cells of the grid. The certificates exclude every side **strictly below** the left endpoints. These local certificates do not settle either endpoint. [Poojan Vachharajani’s separate submission](https://github.com/jlevy/squares/issues/1444) reports $s(43)=7$.

The construction starts with [Joost de Winter’s line weights, selectors and checkers](https://github.com/jlevy/squares/issues/1330). The new boards retain the line arrays and move the mesh to the new side length. For 43 squares, six selector weights increase and 16 point patterns are added. For 58, four weights increase and 31 patterns are added.

One repair illustrates why the symmetry matters. On the board of side $6.944$, the point $(3.472,2.25)$ lies on the vertical midline. A tile centered near $(3.33134,2.21830)$ contains this point at every angle. The point and its reflection therefore pay twice at that location. The [exact ledger and two geometric checks](../verification/external/six-deletions/shortened/) account for all eight images of every pattern.

[Lean deduction](../SquarePacking/Finite/SixDeletions/Shortened.lean#L54) · [Verification commands](../docs/verification.md#lower-bounds-for-43-and-58-squares)

## Seven deletions from a square grid

Can $k^2-7$ unit squares fit below side $k$? For $11\le k\le14$ the answer is **no**. The four smaller boards give strict lower bounds. The ordinary grid supplies the upper bound $k$ in every row.

| $k$ | $n=k^2-7$ | Minimum side | Lean deduction |
| ---: | ---: | --- | --- |
| 7 | 42 | $6.875<s(42)\le7$ | [`minimumSide_42`](../SquarePacking/Finite/SevenDeletions.lean#L14) |
| 8 | 57 | $7.914<s(57)\le8$ | [`minimumSide_57`](../SquarePacking/Finite/SevenDeletions.lean#L19) |
| 9 | 74 | $8.9465<s(74)\le9$ | [`minimumSide_74`](../SquarePacking/Finite/SevenDeletions.lean#L24) |
| 10 | 93 | $9.975<s(93)\le10$ | [`minimumSide_93`](../SquarePacking/Finite/SevenDeletions.lean#L29) |
| 11 | 114 | $s(114)=11$ | [`minimumSide_114`](../SquarePacking/Finite/SevenDeletions.lean#L39) |
| 12 | 137 | $s(137)=12$ | [`minimumSide_137`](../SquarePacking/Finite/SevenDeletions.lean#L51) |
| 13 | 162 | $s(162)=13$ | [`minimumSide_162`](../SquarePacking/Finite/SevenDeletions.lean#L54) |
| 14 | 189 | $s(189)=14$ | [`minimumSide_189`](../SquarePacking/Finite/SevenDeletions.lean#L57) |

The **computer-assisted proof** must account for shared edges. For $42$, $57$ and $74$ squares, a one-sided limit assigns each point of a weighted line to at most one tile. For the four exact values, any smaller packing could be enlarged slightly to separate the closed tiles.

**Why the bound for 93 is strict.** At side $399/40$ the field uses shifted projections. Every tilted tile receives the full charge. Moving and turning the tiles slightly can create overlaps, but the [contact argument](../SquarePacking/Finite/SevenDeletions/Contact.lean) shows that the charge counted twice tends to zero. The field falls $`472\,509`$ ticks short of paying for $93$ tiles, which excludes the endpoint itself.

**Why 114 is different.** The charge on a single tile can fall short. In twelve exceptional regions a tile with a deficit misses a nearby weighted segment. If another tile reaches the segment, that neighbor has enough surplus to pay the deficit. Otherwise the unused weight pays it. A triangle-free graph bounds how often a neighbor can be asked to pay. Grouping the remaining eight regions by center separation leaves a strict margin of $`461\,172`$ ticks.

Lean [constructs the fields](../SquarePacking/Finite/SevenDeletions/Lines.lean) and [assigns the payments](../SquarePacking/Finite/SevenDeletions/Requests.lean) from local interval and graph tests. The [eight replays and real-arithmetic checks](../verification/external/seven-deletions/README.md) supply those tests. For the larger grids see the separate results of [de Winter](https://github.com/jlevy/squares/issues/1325), [his further finite calculations](https://github.com/jlevy/squares/issues/1330) and [Vachharajani](https://github.com/jlevy/squares/issues/1331).

[Paper](../papers/seven-deletions-from-a-square-grid.pdf) · [LaTeX source](../papers/seven-deletions-from-a-square-grid.tex) · [Lean theorems](../SquarePacking/Finite/SevenDeletions.lean) · [Verification](../docs/verification.md#seven-deletions)

## Eight deletions from a square grid

For every integer $k\ge16$, the grid remains optimal after eight deletions, even with unrestricted rotations.

```math
s(k^2-8)=k\qquad(k\ge16).
```

The five cases proved here sharpen [Joost de Winter’s earlier lower bounds](https://github.com/jlevy/squares/issues/1330) to exact values. Each equality extends up to the next square by monotonicity.

| Tiles | Earlier lower bound | Exact value | Consequence | Certificate mass |
| ---: | ---: | --- | --- | ---: |
| 281 | 16.97 | $s(281)=17$ | $s(n)=17$ for $281\le n\le289$ | $280.96314915\ldots$ |
| 316 | 17.974 | $s(316)=18$ | $s(n)=18$ for $316\le n\le324$ | $315.98329300\ldots$ |
| 353 | 18.971 | $s(353)=19$ | $s(n)=19$ for $353\le n\le361$ | $352.99935047\ldots$ |
| 392 | 19.975 | $s(392)=20$ | $s(n)=20$ for $392\le n\le400$ | $391.99943505\ldots$ |
| 433 | 20.974 | $s(433)=21$ | $s(n)=21$ for $433\le n\le441$ | $432.99870001\ldots$ |

**Why a mass below the tile count suffices.** If a packing fit in a smaller square, we could enlarge it slightly inside the board and replace each enlarged tile by a concentric unit square. Even the boundaries would be disjoint, leaving room to tilt every upright tile slightly. Each certificate gives every tilted tile at least one unit of charge. Disjoint tiles cannot count the same charge twice, so they would require more mass than the board contains.

**Sides 17 and 18.** A directional selector specifies a value in each projection. A tile claims it when all those values lie in its projections. A line separating two tiles shows why they cannot both claim it. We extended [Poojan Vachharajani’s side-16 field](https://github.com/jlevy/squares/issues/1444) through the center by reflecting half a strip at side 17 and repeating a full strip at side 18. After refitting the weights, a few [point masses](../verification/external/eight-deletions/selectors/PROOF.md#3-reduced-domain-and-exceptional-cells) cover the remaining shortfalls. One point can work for an entire cell of possible tile centers at every angle.

**Sides 19 through 21.** Here the mass lies on small cells and segments of integer grid lines. The side-21 construction refines [de Winter’s side-22 measure](https://github.com/jlevy/squares/issues/1416) near integer lines. For side 20 we cropped the side-21 table and reoptimized the weights up to symmetry. At side 19 the crop still weighed about $353.03437$. Halving the mesh spacing from $1/24$ to $1/48$ brought the mass below 353 while covering even nearly upright tiles.

**Combined range.** The [Lean corollary](../SquarePacking/Finite/EightDeletions.lean#L170) combines the five local certificates with four cited inputs. These are [Vachharajani at 16](https://github.com/jlevy/squares/issues/1444), [de Winter at 22](https://github.com/jlevy/squares/issues/1416), [Tessera at 23](https://github.com/jlevy/squares/issues/1405) and [asa.jp after Vachharajani from 24 onward](https://github.com/jlevy/squares/issues/1399). Vachharajani’s submission also reports $s(521)=23$. Each local proof is independent of those equalities.

[Selector proof and checks for 17–18](../verification/external/eight-deletions/selectors/README.md) · [Area and line proof and checks for 19–21](../verification/external/eight-deletions/README.md) · [Verification scope](../docs/verification.md#eight-deletions)

## When can a packing beat the grid?

For $6\le x<10$ put $k=\lfloor x\rfloor$. **Every packing with more than $k^2$ tiles wastes strictly more than five units of area.** Thus

```math
W(x)\le5\quad\Longleftrightarrow\quad x\le\sqrt{k^2+5}.
```

On the right-hand interval $P(x)=k^2$. The theorem leaves open whether the grid stays optimal farther to the right.

For each $k=6,7,8,9$ it suffices to consider $k^2<n\le(k+1)^2-5$. The last count requires side at least $k+1$. At each earlier count a lower bound $L_n$ for $s(n)$ gives $L_n^2-n>5$. The closest case is $n=65$, where $8.366602^2-65=5.000029026404$.

The Lean grid theorems take `GridCertificates` for the twelve locally checked measures and `CitedBounds` for the other 32 endpoints. The latter come from the [12 December survey](../verification/external/square-packing/PROVENANCE.md). The grid proof retains that survey's inputs, including those for 43, 58, 75 and 94 tiles. Separate certificates give [stronger bounds for 43 and 58](#lower-bounds-for-43-and-58-squares) and the [exact values](#six-deletions-from-a-square-grid) $s(75)=9$ and $s(94)=10$. [Grid inputs](../SquarePacking/Finite/Endpoints.lean#L50) · [Cited bounds and attribution](../verification/external/square-packing/data/survey.csv) · [Squares Project](https://squaremath.org/frontier.html)

### Fifteen strict side bounds

Each entry gives $s(n)>L$ for independently rotating tiles. The [rational measures](../verification/external/square-packing/data/finite/) include cases used in both proofs. These are the inputs to the original proofs. The [seven-deletion checks](#seven-deletions-from-a-square-grid) give stronger bounds for 42, 74 and 93, and improve the cited grid input for 57. The [source notes](../verification/external/square-packing/PROVENANCE.md) credit the starting measures and explain the changes.

| $n$ | $L$ | $n$ | $L$ | $n$ | $L$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 37 | 6.5 | 66 | 8.445 | 85 | 9.5 |
| 42 | 6.8729 | 67 | 8.5 | 93 | 9.9 |
| 50 | 7.4375 | 74 | 8.8882 | 104 | 10.45 |
| 51 | 7.5 | 83 | 9.383 | 105 | 10.5 |
| 65 | 8.366602 | 84 | 9.45 | 127 | 11.5 |

The rows for $50,66,84,104$ give $s(k^2+k-6)>k+7/16$ for $7\le k\le10$. Strictness matters at $9.9$. Since $s(93)>9.9$, at most 92 squares fit and $W(9.9)\ge6.01$.

[Finite measures](../papers/how-little-can-half-a-unit-cost.pdf#page=3) · [Grid proof](../papers/how-little-can-half-a-unit-cost.pdf#page=7) · [Lean comparison](../SquarePacking/Finite/Grid.lean) · [All 47 inputs](../verification/external/square-packing/inputs.txt)

## Minimum side lengths from the strip measure

```math
s(k^2-1)=k \qquad (k\ge2).
```

In an $a\times b$ rectangle with $a\ge2$ and $b\ge3$, count ordinary area between heights $1$ and $b-1$, and half the length along each of those lines. At heights $4/5$ and $b-4/5$, give mass $1/2$ to each point with integer abscissa strictly between $0$ and $a$.

![A 4-by-4 square with a yellow band between heights 1 and 3. Two navy lines have line density one half. Six marked points at heights 4/5 and 16/5 each have mass one half.](../docs/assets/strip-measure.svg)

This square has total mass $8+4+3=15$. If 15 unit squares fit in a smaller square, we could enlarge the entire packing slightly within the $4\times4$ square. Each of the 15 disjoint enlarged interiors would have mass greater than one, exceeding the available mass. The grid attains $s(15)=4$. The general rectangle count gives both square results in the table, with a separate center argument for $s(3)=2$.

The paper also gives a counterexample to Nagamochi’s original scoring assertion. Shrinking the contact square about its center removes a boundary point of weight $1/2$ and leaves [score at most $242551/250000$](../SquarePacking/StripMeasure/Contact.lean). Shrinking about a vertex instead retains the point on an edge different from the two cut by $y=1$. The [coordinate checks](../verification/external/planar/README.md#the-contact-square) distinguish the two configurations. The counterexample leaves Nagamochi’s rectangle bound undecided. The strip estimate above has an independent proof.

[Paper](../papers/strip-measure.pdf) · [arXiv](https://arxiv.org/abs/2609.37410) · [Strip measure](../SquarePacking/StripMeasure/Measure.lean#L29) · [Rectangle theorem](../SquarePacking/StripMeasure/Rectangle.lean#L69) · [Related covering measures](related-problems.md#covering-measures)

## Narrow rectangles

How far can a row of unit squares be shortened if each square can turn independently? Let $H_n(W)$ be the least height of a **closed** rectangle of width $1\le W<2$ containing $n$ squares. For one or two squares the answer is $n$. For $n\ge3$ there are two candidates, an upright stack and a row that alternates between the walls.

![Two optimal packings in width 1.91, shown sideways. The seven-square row has five diamonds and the six-square row has four squares tilted by 42.23 degrees.](../docs/assets/narrow-strips.svg)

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

[Paper](../papers/unit-squares-in-strips-of-width-below-two.pdf) · [Height and capacity theorems](../SquarePacking/Finite/Narrow.lean) · [Constructions](../SquarePacking/Finite/Narrow/Construction.lean) · [Verification and scope](../docs/verification.md#narrow-rectangles)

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

**Every Göbel staircase, standard strip and longer strip with more than 688 tiles admits a strictly smaller packing**, including after any number of upright extensions. For 1,309 tiles the four staircases resist small perturbations, yet a different arrangement reduces the side from $19+25/\sqrt2$ to **36.651401**.

![The four-staircase Göbel packing of 1,309 squares and a smaller packing built from two blocks and two upright grids.](../docs/assets/goebel-1309.svg)

The two coloured blocks on the right gain six and seven tiles over their integer grids. The resulting bound extends to $s(m^2+13)\le m+0.651401$ for every integer $m\ge36$. For unextended four-staircase packings the [saving in side length](goebel-packings.md#the-half-unit-saving) tends to $1/2$ as the side grows.

The [Göbel results page](goebel-packings.md) includes [23 comparisons](goebel-packings.md#individual-upper-bounds), the [one-tilt packing of 1,544 squares](goebel-packings.md#1544-squares-with-one-tilt) and the [39 counts left by the test](goebel-packings.md#which-counts-remain).

[Paper](../papers/smaller-squares-for-goebel-packings.pdf) · [LaTeX](../papers/smaller-squares-for-goebel-packings.tex) · [Verification status](goebel-packings.md#verification)

**At 688**, a strictly smaller packing of the same number of tiles must vacate at least three of the 108 specified cells on the staircase fronts and central rim. This [restriction on the outer layer](goebel-packings.md#changing-the-outer-layer) leaves the unrestricted optimum open. [Paper](../papers/changing-the-outer-layer-of-a-goebel-square.pdf) · [Verification status](../docs/verification.md#changing-the-outer-layer)

## Approaching an integer from below

The cost $W(k-\delta)$ uses the area of the **smaller** square. Even a shortfall that tends to zero leaves a uniform lower bound of order $k^{3/8}$. How large must the shortfall become before it changes this order?

For large integers $k$ and $0<\delta\le1/2$, define

```math
F(k,\delta)=\max\left\lbrace k^{3/8},\;k^{6/11}\delta^{3/11},\;k^{3/5}\delta^{2/5}\right\rbrace.
```

| Setting | Proved lower bound | Proposed order in the working draft |
| --- | --- | --- |
| Square of side $k-\delta$ | $W(k-\delta)\gtrsim k^{3/8}$ | $F(k,\delta)$ |
| Area excess $s(n)^2-n$ for $n=k^2-m$, $1\le m\le k$ | $\min(m,c k^{3/8})$ for an absolute $c>0$ | $\min(m,\max(k^{3/8},(km)^{3/11},k^{1/5}m^{2/5}))$ |
| Rectangle of large integer height $b$ and width $1\le a=k-\delta\le b$ | $W(a,b)\gtrsim\max(b^{3/8},b/a)$ | $\max(F(b,\delta),b/a,b\sqrt{\delta/a})$ |

The three terms of $F$ exchange dominance at $\delta=k^{-5/8}$ and $\delta=k^{-3/7}$. The [uniform lower bound](../docs/wasted-space.md#approaching-an-integer-from-below) comes from counting chords in the actual container. The two further lower estimates use a signed periodic test and a diagonal Fourier estimate restricted to selected strips. The upper construction packs under shallow sloping roofs and joins two tilted bands. These further arguments remain under review.

The prescribed-count prediction comes from inverting the waste estimate. For instance $m=\lfloor\sqrt k\rfloor$ would give $s(n)-\sqrt n\asymp k^{-13/22}$. Taking a left limit in the rectangle prediction would give deletion cost of order $\max(b^{3/8},b/k)$ to narrow a $k\times b$ grid with fixed height $b$ and $2\le k\le b$.

## Adding squares to a grid

For every integer $k\ge1$, Evan Daniel proved that the grid stays optimal at sides $k\le x<k+c k^{-1/2}$. More generally, for $1\le m\le k$ he proved $s(k^2+m)-k\gtrsim\max\lbrace k^{-1/2},m^{3/8}k^{-5/8}\rbrace$. This completes the earlier periodic-test argument for small $m$ and improves its one-tile bound. Section 5 of his note identifies $k^{-2/5}$ as the target and explores a different periodic weight. The pinned Lean proof of his lower bounds builds with this library. [Issue #1245](https://github.com/jlevy/squares/issues/1245) · [Daniel’s research note](https://github.com/evand/square-packing/blob/dcf08a68d1a1e1c7f17a62fa3dfcf3c58391e532/notes/above-integer-lower-bounds-2026-12-13.md) · [Lean theorems](../vendor/evand/above-int/AboveInt/SqrtAboveInteger.lean#L847)

In *One more square above a grid*, Karakuş proves that every packing beating $k^2$ at side $k+\varepsilon$ leaves at least $c_0\varepsilon^{-3/2}$ area uncovered for sufficiently small $\varepsilon>0$. A packing with an extra tile leaves at most $2k\varepsilon$ in this range. Comparing the two bounds shows that the grid remains optimal for $0\le\varepsilon<c k^{-2/5}$. Throughout this interval $W(k+\varepsilon)=2k\varepsilon+\varepsilon^2$. [Packing obstruction](../SquarePacking/WastedSpace/GridThreshold.lean#L430) · [Grid plateau](../SquarePacking/WastedSpace/GridThreshold.lean#L481)

For all $1\le m\le k$, the side increment satisfies

```math
s(k^2+m)-k\asymp k^{-2/5}+m/k.
```

Lean proves both bounds with constants independent of $k,m$. The lower bound allows arbitrary rotations. The [upper bound](../SquarePacking/WastedSpace/OrientationThreshold.lean#L182) follows from a construction using only three orientations. [Manuscript](../papers/one-more-square-above-a-grid.pdf) · [Proof guide](../docs/wasted-space.md#adding-squares-to-a-grid) · [Bui](https://arxiv.org/abs/2508.04603v2) · [McClenagan](https://arxiv.org/abs/2602.01484)

The [two tilted bands](goebel-packings.md#bounds-for-every-tile-count) give an explicit estimate with $k\ge1$ and **any** $m\ge0$. Upright squares and one tilt suffice at side $k+m/(2k)+3/(2k)^{1/3}$. With one extra tile, the lower bounds above and their [two-orientation counterpart](orientations.md#adding-tiles-to-a-grid) show that the uniform bounds for $s(n)-\sqrt n$ and $s_2(n)-\sqrt n$ have [sharp exponents](../SquarePacking/Finite/Goebel/Sharp.lean#L52).

### The uniform additive gap

For $1\le m\le k$, the side increment has leading term $m/(2k)$ whenever $m$ grows faster than $k^{3/5}$. The following estimate also works all the way down to one extra tile. Fix $0<\eta<2$. Uniformly for $1\le m\le(2-\eta)k$,

```math
s(k^2+m)=\sqrt{k^2+m}+\Theta_\eta(k^{-2/5})
=k+\frac{m}{2k}+\Theta_\eta(k^{-2/5}).
```

Three orientations suffice for the same estimate. With two, the positive remainder has order $k^{-1/3}$. The restriction near the next grid matters. At $m=2k$, that grid already fits the tiles at $k+1$, exactly the linear approximation.

**Waste just above an integer.** Uniformly for large $k$ and $0<r\le1/2$,

```math
W(k+r)\asymp W_3(k+r)\asymp\min\lbrace kr,k^{3/5}\rbrace.
```

The unrestricted order is [Gerko's Theorem 3(a)](https://hexagonmath.org/pdf/2611.01452v1#page=2). The [local Lean proof](../SquarePacking/WastedSpace/AboveGridWaste.lean#L89) combines the grid weight with the diagonal energy bound. At the optimal side the waste for the prescribed count is at least the minimum waste for that side. This gives the [uniform gap](../SquarePacking/Finite/UniformGap.lean#L156) after subtracting the area bound.

[Extra squares and a fixed tilt](../papers/extra-squares-and-a-fixed-tilt.pdf) · [Proof guide](../docs/wasted-space.md#the-uniform-additive-gap) · [Orientation bounds and a common tilt](orientations.md#one-tilt-for-all-large-grids)

### Explicit gains below three fifths

Two strips of tilted rows give $s(k^2+\lfloor k/4\rfloor)\le k+43/\sqrt{10}-13$ for every $k\ge46$. At $k=165$ another pair of strips fits 27,308 squares, a gain of 83. The same slope gives $s(k^2+\lfloor k/2\rfloor)<k+0.597$ for every $k\ge165$. For all $k\ge6095$ we obtain $s(k(k+1))<k+3/5$.

[Constructions and orientation counts](orientations.md#tilted-rows-below-three-fifths) · [Averaging the ends](../docs/wasted-space.md#averaging-the-ends-of-tilted-rows) · [Paper](../papers/tilted-rows-above-a-square-grid.pdf)

### Other arguments under review

The earlier working arguments give the following estimates for $0<\delta\le1/2$.

| Question | Proposed estimate | Argument |
| --- | --- | --- |
| Enlarging one side | $W(a,k+\delta)\gtrsim\min(a\delta,a^{3/5})$ for $a>0$ | Count complete crossings with their sign and control the errors along the paths. |
| A second argument for extra tiles | $`m\lesssim\sqrt\delta\,E^2`$ if $k^2+m$ tiles fit at side $k+\delta$ with waste $E$ and $m\ge1$ | Average translated lattices with unequal exclusion widths in the two coordinates. |
| Keeping one side integral | $m\lesssim\delta E^2$ if $ab+m$ tiles fit in $a\times(b+\delta)$ with $a,b,m$ positive integers and $E=a\delta-m$ | Use the same lattice argument with one unrestricted coordinate. |

For $\delta=o(k^{-2/5})$, the signed crossing argument gives proposed bounds between $(1-o(1))k\delta$ and $(2+o(1))k\delta$. Complete normal crossings shorten the displacement by a factor $\cos\theta$, while gaps lengthen it. This distinction disappears when one only measures distance to the nearest integer.

The lattice argument gives the one-tile exponent $-4/5$ independently of the Fourier estimate. It also predicts $W(k+\delta)\sim2k\delta$ for $\delta=o(k^{-2/3})$.

[Proof guide for extra tiles](../docs/wasted-space.md#adding-squares-to-a-grid) · [Rotated lattice repairs](related-problems.md#repairing-a-rotated-lattice)

<a id="lean-coverage"></a>

## Verification

```lean
import SquarePacking
```

The [packing model](../SquarePacking/Geometry/Basic.lean#L29) defines [containment and disjointness](../SquarePacking/Geometry/Basic.lean#L163) and [minimum waste](../SquarePacking/Geometry/Basic.lean#L249). The [threshold definitions](../SquarePacking/Deficiency/Basic.lean#L158) distinguish the final deletion count that forces side $k$ from the first that allows compression. The Lean name for $\lVert x\rVert$ is `SquarePacking.integerDistance`.

For the extra $1/(84L)$ gain, Lean constructs the fine measure from `field16.txt` and proves that a signed shift along either axis gains at most $`649050539567\,|t|/32000000000`$ in mass. The proof includes integration of the new chords, reduction to aligned 23-cell windows, and a kernel check of the table sums. Lean [assembles the field](../SquarePacking/Finite/Patches.lean) from rectangle contributions and counts each supplement in overlaps. The [triangle estimate](../SquarePacking/Finite/Patches/Triangle.lean) uses planar Brunn–Minkowski. The external replays supply the cells and local coverage tests for both meshes. [Fine density](../SquarePacking/Finite/FineGrid.lean) · [Wall-gain theorem](../SquarePacking/Finite/FineGrid/Windows.lean) · [Kernel certificate](../SquarePacking/Finite/FineGrid/Certificate.lean) · [Verification guide](../docs/verification.md#finite-squares-and-half-integer-rectangles)

The [continuous checks](../verification/external/square-packing/reduction.py) cover the angular bins, integer periods and the small-tilt estimates for the wall. The grid comparison also needs the cited bounds. [Checker](../verification/external/square-packing/README.md) · [Paper](../papers/how-little-can-half-a-unit-cost.pdf) · [Cited bounds](../SquarePacking/Finite/Endpoints.lean)

The [local Göbel bound](../SquarePacking/Finite/Goebel.lean) and [rigidity at equality](../SquarePacking/Finite/Goebel/Rigidity.lean) use only the hypotheses on the selected tiles. Lean also proves the [counts and continuity](../SquarePacking/Finite/Goebel/Motion.lean). [Exact coordinate checks](../verification/external/planar/README.md#göbel-packings) verify the full construction, the selected rows and columns, the sliding row and the eight-square motion.

For the [global improvements](goebel-packings.md#verification), the [finite checker](../verification/external/goebel/README.md) verifies rational layouts and comparisons below side 100. Lean proves the [1,309-square assembly from two blocks](../SquarePacking/Finite/Goebel/Composition.lean) and derives the [common cutoffs](../SquarePacking/Finite/Goebel/Cutoffs.lean#L116) and [standard-strip cutoffs](../SquarePacking/Finite/Goebel/Strips.lean#L93) from the finite inputs. The [strict improvement from side 100](../SquarePacking/Finite/Goebel/Comparison.lean), [half-unit limit](../SquarePacking/Finite/Goebel/Savings.lean) and [bounds for every tile count](../SquarePacking/Finite/Goebel/Upper.lean) are proved entirely in Lean.

| Formal result | Lean declarations and proofs |
| --- | --- |
| Sharp order of waste at half-integer sides | [halfInteger_three_fifths_theta](../SquarePacking/WastedSpace.lean#L81) |
| Real rectangles and squares, lower bounds | [uniformWaste_three_fifths](../SquarePacking/WastedSpace.lean#L22) · [halfInteger_three_fifths](../SquarePacking/WastedSpace.lean#L35) · [minimumWaste_fixed_fraction_three_fifths](../SquarePacking/WastedSpace.lean#L68) |
| Square waste, upper bound for all large sides and sharp order away from integers | [Three orientations](../SquarePacking/WastedSpace/Orientations.lean#L125) · [Unrestricted upper bound](../SquarePacking/WastedSpace/Orientations.lean#L144) · [Both bounds](../SquarePacking/WastedSpace/Orientations.lean#L150) |
| Sharp half-integer minimum from six certificates and the periodic field | [Measure bound](../SquarePacking/Finite/Measure.lean#L69) · [Half-integer theorem](../SquarePacking/Finite/HalfIntegers.lean#L35) · [Sharpness](../SquarePacking/Finite/HalfIntegers.lean#L54) |
| Rectangle waste and enlargement from local field estimates | [Both parity bounds](../SquarePacking/Finite/Rectangles.lean#L40) · [Strict gain for the fine field](../SquarePacking/Finite/Envelope.lean#L72) |
| 43 and 58 squares | [Line and selector budgets](../SquarePacking/Finite/SixDeletions/Shortened.lean#L42) · [43](../SquarePacking/Finite/SixDeletions/Shortened.lean#L86) · [58](../SquarePacking/Finite/SixDeletions/Shortened.lean#L91) · [External checks](../verification/external/six-deletions/shortened/) |
| Six deletions | [Strict enlargement](../SquarePacking/Finite/StrictCover.lean) · [Wall budget](../SquarePacking/Finite/SixDeletions/Budget.lean) · [Cap and line density](../SquarePacking/Finite/SixDeletions/CapLine.lean) · [Extension to rectangles](../SquarePacking/Finite/SixDeletions/Extension.lean) · [Local interpolation](../SquarePacking/Finite/SixDeletions/Interpolation.lean) · [Side-nine cover](../SquarePacking/Finite/SixDeletions/Nine.lean) · [Probe limits](../SquarePacking/Finite/SixDeletions/ProbeLimits.lean) · [Rectangle and square bounds](../SquarePacking/Finite/SixDeletions.lean) · [External checks](../verification/external/six-deletions/README.md) |
| Seven deletions at sides 7–14 | [Boundary limits](../SquarePacking/Finite/SevenDeletions/Boundary.lean) · [Shared edges](../SquarePacking/Finite/SevenDeletions/Contact.lean) · [Ownership and selector counting](../SquarePacking/Finite/SevenDeletions/Charge.lean) · [Rotation after enlargement](../SquarePacking/Finite/SevenDeletions/Tilt.lean) · [Compensation](../SquarePacking/Finite/SevenDeletions/Compensation.lean) · [Eight bounds](../SquarePacking/Finite/SevenDeletions.lean) · [External checks](../verification/external/seven-deletions/README.md) |
| Eight deletions at sides 17–18 | [Point test](../SquarePacking/Finite/EightDeletions/Selectors.lean#L107) · [Selector counting](../SquarePacking/Finite/EightDeletions/Selectors.lean#L161) · [281 through 289](../SquarePacking/Finite/EightDeletions/Selectors.lean#L204) · [316 through 324](../SquarePacking/Finite/EightDeletions/Selectors.lean#L213) · [External coverage](../verification/external/eight-deletions/selectors/README.md) |
| Eight deletions at sides 19–21 | [Reflected charges](../SquarePacking/Finite/EightDeletions.lean#L63) · [Disjoint counting](../SquarePacking/Finite/EightDeletions.lean#L99) · [353 through 361](../SquarePacking/Finite/EightDeletions.lean#L145) · [392 through 400](../SquarePacking/Finite/EightDeletions.lean#L154) · [433 through 441](../SquarePacking/Finite/EightDeletions.lean#L163) · [External coverage](../verification/external/eight-deletions/README.md) |
| Strict thresholds and grid comparison | [Local endpoints](../SquarePacking/Finite/Endpoints.lean#L94) · [Extra tiles](../SquarePacking/Finite/Grid.lean#L51) · [Exact threshold](../SquarePacking/Finite/Grid.lean#L88) |
| Exact heights in narrow rectangles | [Odd counts](../SquarePacking/Finite/Narrow.lean#L52) · [Even counts](../SquarePacking/Finite/Narrow.lean#L67) · [Open capacity](../SquarePacking/Finite/Narrow.lean#L145) · [External tile bounds](../verification/external/narrow/README.md) |
| Göbel packings | [General theorem](../SquarePacking/Finite/Goebel.lean#L163) · [Layers](../SquarePacking/Finite/Goebel.lean#L176) · [Thirteen tiles](../SquarePacking/Finite/Goebel.lean#L186) · [Outer layer](../SquarePacking/Finite/Goebel/Ring.lean) |
| Tilted rows | [Strip geometry](../SquarePacking/Finite/TiltedRows/Strip.lean#L146) · [Induction](../SquarePacking/Finite/TiltedRows/Repeat.lean#L70) · [Closed bound](../SquarePacking/Finite/TiltedRows/Envelope.lean#L129) · [External checks](../verification/external/tilted-rows/) |
| Additive gap above a grid | [Uniform waste transition](../SquarePacking/WastedSpace/AboveGridWaste.lean#L89) · [Both baselines](../SquarePacking/Finite/UniformGap.lean#L156) · [Fixed tilt](../SquarePacking/Finite/Goebel/FixedTilt.lean#L55) · [Starting grid sizes](../SquarePacking/Finite/GridCutoffs.lean#L88) |
| Small-angle estimate and phase transport | [Diagonal mode](../SquarePacking/Fourier/DiagonalRigidity.lean#L61) · [Phase predictions](../SquarePacking/Transport/RealPrediction.lean#L197) · [Transverse interaction](../SquarePacking/Transport/JointFlow.lean#L109) |
| Strict compression of integer rectangles | [Chord count](../SquarePacking/Deficiency/ChordCounting.lean#L249) · [Height estimate](../SquarePacking/Deficiency/CompressionNecessity.lean#L138) · [Rigidity](../SquarePacking/Fourier/IntegerRigidity.lean#L13) · [Exponent](../SquarePacking/Deficiency/Compression.lean#L99) |
| Deletion lower bound and exact left limit | [cStar_three_eighths](../SquarePacking/Deficiency.lean#L23) · [Count stabilization](../SquarePacking/Deficiency/Basic.lean#L215) · [tendsto_minimumWaste_left_cStar](../SquarePacking/Deficiency.lean#L32) |
| Deficiency coefficients | [Paths](../SquarePacking/Deficiency/Coefficients/Paths.lean#L61) · [Four-wall estimate](../SquarePacking/Deficiency/Coefficients/Budget.lean#L53) · [Split contacts](../SquarePacking/Deficiency/Coefficients/Charging.lean#L49) · [Middle angles](../SquarePacking/Deficiency/Coefficients/Middle.lean#L54) · [Block counts and loss](../SquarePacking/Deficiency/Coefficients/Blocks.lean#L47) · [Limit points](../SquarePacking/Deficiency/Coefficients/Limits.lean#L45) · [Checks](../verification/external/coefficients/README.md) |
| Effective deficiency | [Projection radii](../SquarePacking/Deficiency/Effective/Projection.lean#L73) · [Perimeter test](../SquarePacking/Deficiency/Effective/Levels.lean#L148) · [Fourier scale](../SquarePacking/Deficiency/Effective/Tail.lean#L101) · [Conditional bound](../SquarePacking/Deficiency/Effective/Bound.lean#L104) · [External inputs](../verification/external/effective/README.md) |
| Interval bounds for deletions | [Notch](../SquarePacking/Deficiency/Steps/Corner.lean#L224) · [Border and join](../SquarePacking/Deficiency/Steps/Join.lean) · [Overlap](../SquarePacking/Deficiency/Steps/Overlap.lean) · [Envelope](../SquarePacking/Deficiency/Steps/Envelope.lean#L59) · [External checks](../verification/external/steps/README.md) |
| Deletion upper bound $O(k^{2/5})$ using Evan Daniel’s formalization of Ryu’s staircase | [cStar_isBigO_two_fifths](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L53) · [Source and attribution](../vendor/evand/README.md) |
| Strip measure and rectangle bounds | [Total mass](../SquarePacking/StripMeasure/Measure.lean#L52) · [Mass of one enlarged tile](../SquarePacking/StripMeasure/Measure.lean#L77) · [One direction](../SquarePacking/StripMeasure/Rectangle.lean#L69) · [Both directions](../SquarePacking/StripMeasure/Rectangle.lean#L90) |
| Minimum sides | [minimumSide_lower](../SquarePacking/StripMeasure.lean#L18) · [minimumSide_sq_sub_one](../SquarePacking/StripMeasure.lean#L71) · [Three squares](../SquarePacking/StripMeasure/SmallBox.lean#L89) |
| Lower bounds below an integer, including the prescribed-count bound for $0\le m\le k$ | [Square](../SquarePacking/WastedSpace/BelowInteger.lean#L126) · [Height](../SquarePacking/WastedSpace/BelowInteger.lean#L107) · [Aspect ratio](../SquarePacking/WastedSpace/BelowInteger.lean#L149) · [Prescribed count](../SquarePacking/WastedSpace/BelowInteger.lean#L192) |
| Extra tiles and exact grid plateau | [Daniel’s earlier bound](../vendor/evand/above-int/AboveInt/SqrtAboveInteger.lean#L847) · [One extra tile](../SquarePacking/WastedSpace/GridThreshold.lean#L444) · [Uniform lower bound](../SquarePacking/WastedSpace/GridThreshold.lean#L437) · [Matching upper bound](../SquarePacking/WastedSpace/OrientationThreshold.lean#L182) · [Tile sign, transverse count and diagonal Fourier estimate](../docs/wasted-space.md#adding-squares-to-a-grid) |

The matching $3/8$ upper exponent for deletions uses Ryu’s staircase construction. The full waste profiles below integers and the lattice discrepancy estimates still have manuscript-only steps.
