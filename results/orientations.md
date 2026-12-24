# Orientations and tilt in square packing

[All results](../README.md#results) · [Theorems](#theorems) · [Square packing](square-packing.md) · [Proof guide](../docs/wasted-space.md#counting-tilted-tiles) · [Papers](../papers/README.md) · [Verification](#verification)

At half-integer sides, **three orientations** suffice to attain the optimal order of waste. Shrinking an integer grid with the optimal order of deletions takes **four**. Which angles must occur, and how many tiles must use them?

An **orientation** is a signed angle modulo a quarter turn. Its **inclination** $\alpha_Q$ is the absolute value of the representative in $[-\pi/4,\pi/4)$. Thus $+\theta$ and $-\theta$ give two orientations but one inclination when $0<\theta<\pi/4$.

For $N$ unit squares packed at side $L$, the waste is $E=L^2-N$. With at most $j$ freely chosen orientations, write $W_j(L)$ for the minimum waste and $s_j(N)$ for the minimum side. Without an orientation limit these are $W_\infty=W$ and $s(N)$.

## Theorems

### Waste, minimum side and grid thresholds

Here $k$ is a large integer. Away from integers, we assume $\mathrm{dist}(L,\mathbb Z)\ge\delta$ for a fixed $\delta>0$.

| Question | Result |
| --- | --- |
| [How much waste is unavoidable?](#the-cost-of-limiting-orientations) | Away from integers, $W_1(L)\asymp L$, $W_2(L)\asymp L^{2/3}$ and $W_j(L)\asymp L^{3/5}$ for $j\ge3$. |
| [How much side length suffices for $N$ tiles?](#upper-bounds-for-every-tile-count) | Above $\sqrt N$, the extra side is at most $3/(2\sqrt N)^{1/3}$ with two orientations and $1000/N^{1/5}$ with three, for every $N\ge1$. |
| [What changes near an integer?](#two-orientations-near-integers) | For two orientations the transition scales are $k^{-1/3}$ above $k$ and $k^{-1/2}$ below it. |
| [Can the same tilt work for all large grids?](#one-tilt-for-all-large-grids) | For $\lfloor\alpha k\rfloor$ extra tiles, a single pair works below $k+\alpha/2+\Delta$ for every $k\ge27/(2\Delta^3)$ when $0<\alpha/2<\alpha/2+\Delta<1$. |
| [How many tiles fit below $k+3/5$?](#tilted-rows-below-three-fifths) | With one fixed tilt and upright squares, $\lfloor k/4\rfloor$ extra tiles fit from $k=47$, $\lfloor k/2\rfloor$ from $165$ and $k$ from $6187$. Each range uses its own tilt. |
| [When do two orientations attain the minimum side?](#noninteger-optima) | For all sufficiently large $n$, $s_2(n)=s(n)$ exactly when $s(n)$ is an integer. Every noninteger optimum in this range uses at least three distinct inclinations. |
| [Can a fixed finite list of angles suffice?](#a-fixed-set-of-angles) | At every sufficiently large noninteger side, an upright grid and one freely chosen tilt can improve any packing using that list. |
| [What if the angles are fixed at zero and 45 degrees?](#upright-squares-and-diamonds) | For $N\ge10^{12}$ a noninteger optimum requires a tile strictly between these inclinations. The geometric proof is under review. |
| [How many deletions let the grid shrink?](#strict-compression) | For a $k\times k$ grid, the minimum has order $k^{1/2}$ with two orientations, $k^{2/5}$ with three and $k^{3/8}$ with four or more. |
| [When does one extra tile fit?](#adding-tiles-to-a-grid) | The extra side needed for $k^2+1$ tiles has order $1$ with one orientation, $k^{-1/3}$ with two and $k^{-2/5}$ with three or more. |

### Tilt counts

Suppose $E=O(L^{3/5})$. Let $T(x)$ count the tiles with inclination at least $x$. A threshold $x=L^{-\beta}$ with $0<\beta\le2/5$ is **sharp** if $T(x)\asymp L^{6/5+3\beta/2}$.

| Question | Result |
| --- | --- |
| [Which tilts are unavoidable?](#how-many-tiles-must-turn) | Away from integer sides, the same packing has $\Omega(L^{9/5})$ tiles at scale $L^{-2/5}$ and $\Omega(L^{6/5})$ at scale $L^{-1/5}$. |
| [How many tiles can tilt by at least $x$?](#the-upper-tail) | $T(x)\lesssim L^{6/5}x^{-3/2}$ for $L^{-2/5}\le x\le\pi/4$. For each $x$, at most five orientations suffice to attain this order. |
| [How many thresholds can be sharp together?](#sharp-counts-at-several-thresholds) | Away from integers, the maximum for $m\ge3$ orientations is $m-2$ fixed exponents. Only the first $m-2$ terms of $2/5,1/5,1/10,\ldots$ attain this maximum. |
| [Which limiting counts can coexist?](#prescribing-the-limiting-counts) | A nonnegative profile of normalized lower limits $c_\beta$ occurs exactly when $\sum_\beta\sqrt{c_\beta}<\infty$. The positive limits can occur on any finite or countably infinite set of exponents. |

## The cost of limiting orientations

Suppose $\mathrm{dist}(L,\mathbb Z)\ge\delta$ for a fixed $0<\delta\le1/2$. As $L$ grows, the minimum waste has the following orders.

| Available orientations | Minimum waste | One choice attaining the order |
| --- | --- | --- |
| One | $\Theta_\delta(L)$ | Upright grid |
| Two | $\Theta_\delta(L^{2/3})$ | Grid and one tilt of order $L^{-1/3}$ |
| Three or more | $\Theta_\delta(L^{3/5})$ | Grid and tilts $-\theta,+\gamma$ with $\theta\asymp L^{-2/5}$ and $\gamma\asymp L^{-1/5}$ |

The upper bounds hold for all sufficiently large real $L$. The lower bounds allow every angle to depend on $L$. For fixed $0<r<1$, the ratio $W_2(k+r)/W_\infty(k+r)$ therefore grows like $k^{1/15}$. At integer sides a grid has zero waste.

### Why two orientations cost more

Write $`p=L\,\mathrm{dist}(L,\mathbb Z)`$. For one orientation a [chord argument](../SquarePacking/WastedSpace/Chords.lean#L122) gives $E\gtrsim p$. With two orientations it gives $bp\lesssim E$, where $b$ is the largest inclination. For small $b$ a [Fourier estimate](../SquarePacking/WastedSpace/BoundedTilt/Energy.lean#L68) gives $p\lesssim E+bE^2$. Combining the inequalities yields $E\gtrsim\min\lbrace p,p^{2/3}\rbrace$. If $b$ is bounded away from zero the chord bound alone suffices.

### How the third orientation helps

Place an integer grid in a corner and fill the two remaining bands with parallel stacks. A quarter turn lets the second band reuse the tilt of the first. For bands of width $h$, the stacks lose $O(L/\sqrt h)$ area. Filling the ends with upright cells costs $O(h)$, giving $h\asymp L^{2/3}$ for two orientations. Two staircase layers reduce the cost of the ends to $O(h^{3/4})$. Balancing the costs now gives $h\asymp L^{4/5}$ and waste $O(L^{3/5})$.

![A block of 2,041 squares. Teal squares have the same inclination in both layers. In the enlarged rows, the line through the starting vertices changes slope.](../docs/assets/three-orientation-block.svg)

The block shown has 2,041 tiles, with $q=8$ and width offset $1/2$ in the [exact check](../verification/external/orientations/README.md#staircase-blocks). The dots mark the starting vertices. In the upper layer the next tile advances one unit along its edge and slides a little in the perpendicular direction. This changes the slope of the row of starting vertices while preserving the tile orientation. The row count resets the output width to the interval needed by the next block.

### Upper bounds for every tile count

An upright grid and two bands sharing a single tilt give $s_2(N)<\sqrt N+1/2$ for **every $N\ge10000$**. Allowing the stack height to depend on $N$ gives the first bound below. The second follows by combining it with the three-orientation waste estimate.

```math
s_2(N)-\sqrt N\le \frac{3}{(2\sqrt N)^{1/3}},
\qquad
s_3(N)-\sqrt N\le \frac{1000}{N^{1/5}}
\qquad(N\ge1).
```

The powers $N^{-1/6}$ and $N^{-1/5}$ are sharp as uniform orders. At $N=k^2+1$, the [one-extra-tile bounds](#adding-tiles-to-a-grid) have these orders, while $\sqrt{k^2+1}-k\le1/(2k)$. At perfect squares both gaps vanish.

[Choosing the stack height](goebel-packings.md#bounds-for-every-tile-count) · [Theorem 4](../papers/smaller-squares-for-goebel-packings.pdf#page=6) · [Lean proof of sharpness](../SquarePacking/Finite/Goebel/Sharp.lean#L52)

### A fixed set of angles

**Fix any finite list $S$ of orientations.** At every sufficiently large noninteger side $L$, any packing using only $S$ admits a strictly smaller square for the same tiles. The replacement uses the upright orientation and at most one freely chosen tilt. The threshold depends on $S$.

If every nonzero inclination is at least $\theta_0>0$, then at $L=k+r$, $0<r<1$, the projection bound limits the measure of heights meeting tilted tiles to $CE/\theta_0$. Almost every other horizontal line loses at least $r$, since its covered length is integral. Hence

```math
E\ge \frac{r\theta_0 L}{\theta_0+Cr}.
```

The key is to make this bound uniform in $r$. If $N\le k^2$, the grid at side $k$ already wins. If $N>k^2$, the [signed grid test](../SquarePacking/WastedSpace/OrientationThreshold/Test.lean#L208) forces some inclination in $(0,Dr]$ for small $r$. A fixed list has a positive gap above zero, so $r$ is bounded away from zero. The displayed estimate now gives $E\ge c_S L$ for a constant $c_S>0$.

In this second case the saving is at least **$c_S/4$** for all sufficiently large $L$. Reducing the side by $c_S/4$ costs at most $c_S L/2$ in area. The new packing wastes only $O(L^{2/3})$, so there is room for all $N$ squares. This covers [upright squares and diamonds](#upright-squares-and-diamonds) without giving a numerical cutoff.

[Proof of Theorem 3](../papers/smaller-squares-for-goebel-packings.pdf#page=6) · [Lean proof](../SquarePacking/WastedSpace/FixedOrientations/Improvement.lean#L55)

[Three orientations suffice for optimal-order square packing](../papers/three-orientations-suffice-for-optimal-order-square-packing.pdf) · [LaTeX](../papers/three-orientations-suffice-for-optimal-order-square-packing.tex) · [Block checks](../verification/external/orientations/README.md#staircase-blocks)

## Two orientations near integers

For large integers $k$ and $0<r\le1/2$ the two sides have different transition scales. The implied constants are uniform in $r$.

| Side | Minimum waste with at most two orientations | Where the terms balance |
| --- | --- | --- |
| $k+r$ | $\asymp\min\lbrace kr,k^{2/3}\rbrace$ | $r=k^{-1/3}$ |
| $k-r$ | $\asymp\max\lbrace \sqrt k,(k^2r)^{1/3}\rbrace$ | $r=k^{-1/2}$ |

### Above the integer

The sign of the transported phase forces nearly a full turn on most lines once the waste is much smaller than $kr$. A second proof in Lean uses the [summed signed estimate](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L155) for very small $r$. If $E$ is smaller than a sufficiently small multiple of $kr$, at least $kr$ extra tiles fit and the chord bound gives $b\lesssim E/k$. The signed estimate charges the extra count to $809r$ times the angular energy $A$, so $k\le809A$. The bound $A\lesssim E+bE^2$ now gives $E\gtrsim k^{2/3}$. For larger $r$ the estimate away from integers applies.

### Below the integer

Even a tiny shortfall prevents a horizontal line from crossing $k$ full tile widths. For $L=k-r$, Lean combines the [middle-height chord count](../SquarePacking/WastedSpace/TwoOrientationBelow/Sections.lean) with a [weighted Fourier estimate](../SquarePacking/WastedSpace/TwoOrientationBelow/Separation.lean#L112). For sufficiently large $k$ they give [two inequalities](../SquarePacking/WastedSpace/TwoOrientationBelow/Height.lean#L216) for every packing with at most two orientations,

```math
L\lesssim E^2,\qquad rL\lesssim E+E^3/L.
```

The first forces $E\gtrsim\sqrt k$ for every positive shortfall. Multiplying the second by $L$ and using the first gives $rk^2\lesssim E^3$. The second term dominates for $r>k^{-1/2}$.

**Matching construction.** Set $u=\max\lbrace \sqrt{k},(k^2r)^{1/3}\rbrace$ and $n=\lceil u\rceil$. Use an upright core of side $k-n$ and bands of height $h=n-r$. A stack of $n$ squares tilted by $\theta$ has height $n\cos\theta+\sin\theta$. To fit it exactly, solve $h^2(1+t^2)=(n+t)^2$ with $t=\tan\theta>0$. The [short-stack proof](../SquarePacking/WastedSpace/Staircase/Short.lean) finds a solution with $t\le16u/k$ for all sufficiently large $k$. Both the cost of the stacks, $O(kt)$, and the cost of filling the ends, $O(h)$, are then $O(u)$.

### Deleting tiles from the grid

With two orientations, shrinking a $k\times k$ grid requires $\Theta(\sqrt k)$ deletions. The same order holds if one direction must be upright. For unrestricted orientations the corresponding order is [$k^{3/8}$](square-packing.md#the-cost-of-shrinking-a-perfectly-tiled-square). More generally, uniformly for integers $1\le m\le k$,

```math
s_2(k^2-m)^2-(k^2-m)\asymp
\min\lbrace m,\max\lbrace\sqrt k,(km)^{1/3}\rbrace\rbrace.
```

[Two-orientation square packing near integers](../papers/two-orientation-square-packing-near-integers.pdf) · [LaTeX](../papers/two-orientation-square-packing-near-integers.tex)

## Noninteger optima

For all sufficiently large tile counts $n$,

```math
s_2(n)=s(n)\quad\Longleftrightarrow\quad s(n)\in\mathbb Z.
```

At an integer optimum the area bound guarantees enough grid cells. Now suppose $L=s(n)$ is noninteger and put $k=\lceil L\rceil$, $r=k-L$. Even counting opposite tilts together, every optimal packing has at least $cU(k,r)$ tiles outside **any two inclinations**, where $c>0$ is absolute and

```math
U(k,r)=\max\lbrace\sqrt k,(k^2r)^{1/3}\rbrace.
```

Thus the angles $0,\theta,-\theta$ cannot suffice. The result gives no numerical cutoff for $n$. Some [intervals of counts](#strict-compression) require at least four inclinations.

**Question left open here.** Does a fixed number of orientations suffice to attain the exact maximum tile count at every side length if the angles can be chosen anew for each side?

### A smaller square with more tiles

Take any noninteger side $L=k-r$ with $0<r<1$ and $k$ sufficiently large. Suppose a two-orientation packing holds $N>(k-1)^2$ squares. For an absolute $c>0$, three orientations fit at least $N+cU(k,r)$ tiles at side $L-cU(k,r)/k$. The construction gives a uniform bound for every shortfall $0<u\le 2$,

```math
W_3(k-u)\le6752\max\lbrace k^{3/7},k^{7/11}u^{4/11}\rbrace
\lesssim k^{-1/33}U(k,u).
```

The factor $k^{-1/33}$ tends to zero uniformly, even if $u$ is arbitrarily small. The extra range up to $u=2$ allows the improvement to cross an integer.

**Side savings.** If the restricted minimum $L=s_2(n)$ is itself noninteger, take $k=\lceil L\rceil$ and $r=k-L$ at that side. The third orientation then saves the same order of side length as allowing arbitrary rotations,

```math
s_2(n)-s_3(n)\asymp s_2(n)-s(n)\asymp U(k,r)/k.
```

[Three orientations are necessary at large noninteger optima](../papers/three-orientations-are-necessary-at-large-noninteger-optima.pdf) · [LaTeX](../papers/three-orientations-are-necessary-at-large-noninteger-optima.tex) · [Proof guide](../docs/wasted-space.md#noninteger-optima)

## Upright squares and diamonds

An explicit cutoff is available for two **prescribed** orientations. Suppose every tile is upright or turned through $45^\circ$. Write $L=m+x$ with $m=\lfloor L\rfloor$ and $0<x<1$. The working manuscript gives

```math
N>m^2\;\Longrightarrow\;x>1/33,\qquad N>m^2\;\text{ and }\;L\ge32\;\Longrightarrow\;E>L/20.
```

The restriction on $x$ holds at every side. The proof counts transitions from upright tiles to diamonds on horizontal and vertical lines. Short gaps force empty triangles beside a tile. Counting those triangles off periodic strips gives the restriction on $x$ and then the linear waste bound.

For **$N\ge10^{12}$ with $s(N)$ noninteger**, every optimum must contain a tile with inclination strictly between $0^\circ$ and $45^\circ$. Otherwise $L=s(N)\ge10^6$ and a grid with two tilted bands fits the tiles at side $L-1/2000$. The [variable-height construction](goebel-packings.md#bounds-for-every-tile-count) gives $m<s(m^2+j)\le s_2(m^2+j)<m+1/33$ for integers $m\ge10^6$ and $1\le j\le m/100$.

The [freely chosen pair of orientations](#noninteger-optima) has a separate asymptotic theorem. For the more structured [Göbel packings](goebel-packings.md), explicit improvements start at much smaller counts.

[Working manuscript](../papers/upright-squares-and-diamonds.pdf) · [LaTeX](../papers/upright-squares-and-diamonds.tex) · [Conditional Lean estimates](../SquarePacking/Finite/Diamonds.lean)

## Strict compression

Write $D_j(k)$ for the fewest deletions from a $k\times k$ grid that let the remaining tiles fit at a side **strictly below** $k$ with at most $j$ orientations. The angles may depend on $k$.

| Available orientations | Deletions $D_j(k)$ | Angles in the construction |
| --- | --- | --- |
| Two | $\Theta(k^{1/2})$ | Grid and parallel stacks |
| Three | $\Theta(k^{2/5})$ | Add a common tilt for the end columns |
| Four or more | $\Theta(k^{3/8})$ | Add one tilt for the walls |

Four is the least budget that attains the [unrestricted order](square-packing.md#the-cost-of-shrinking-a-perfectly-tiled-square). Three orientations cost a factor of order $k^{1/40}$ more. The lower bound for three still holds if **both signs** of each of three inclinations are allowed.

### When four orientations beat three

For suitable $C,c>0$, all large $k$ and every integer $Ck^{3/8}\le m\le ck^{2/5}$, put $n=k^2-m$. Then

```math
k-1<\sqrt n\le s(n)\le s_4(n)<s_3(n)=k.
```

The grid gives the upper bound $s_3(n)\le k$. Four orientations allow strict compression throughout this range by discarding further tiles. Every unrestricted optimum here uses at least four inclinations. In fact, any list of three inclinations misses at least $ck^{2/5}$ tiles in every packing of side less than $k$ in this range. Whether four always attain the exact optimum remains open here.

### Four simultaneous tilt counts

Suppose $n$ tiles fit at a side strictly below $k$ and $m=k^2-n\le C_0 k^{3/8}$. Every such packing has all four populations below, regardless of its orientation budget. The constants depend only on $C_0$.

| Absolute inclination | Required tiles | Where they occur in the four-orientation example |
| --- | --- | --- |
| At most $C_1 k^{-11/16}$ | $\Omega(k^2)$ | Upright grid |
| $\asymp k^{-5/8}$ | $\Omega(k^{13/8})$ | Long stacks |
| $\asymp k^{-1/4}$ | $\Omega(k^{9/8})$ | End columns |
| $\asymp k^{-1/8}$ | $\Omega(k^{3/4})$ | Wall blocks |

The intervals are disjoint. Even the best list of one, two or three inclinations therefore misses $\Omega(k^{13/8})$, $\Omega(k^{9/8})$ or $\Omega(k^{3/4})$ tiles, respectively. The construction attains all three orders at once.

[How many orientations does strict compression need?](../papers/how-many-orientations-does-strict-compression-need.pdf) · [LaTeX](../papers/how-many-orientations-does-strict-compression-need.tex) · [Proof guide](../docs/wasted-space.md#strict-compression) · [Finite checks](../verification/external/orientations/README.md#strict-compression)

## Adding tiles to a grid

How much must the side increase to fit $k^2+m$ squares? For integers $1\le m\le k$ the following orders hold uniformly in $m$.

| Orientations | $s_j(k^2+m)-k$ |
| --- | --- |
| One | $\Theta(1)$ |
| Two | $\Theta(k^{-1/3}+m/k)$ |
| Three or more | $\Theta(k^{-2/5}+m/k)$ |

At side $k+r$, the exact maximum is $k^2$ throughout $0\le r<c$ with one orientation and $0\le r<c k^{-1/3}$ with two, for an absolute $c>0$. The two-orientation upper bound uses an upright grid and a single chosen tilt. The lower bound allows both angles to vary.

**Why the first extra tile matters.** The signed weight in *Tilt scales and one extra square* gives an obstruction that the waste estimate alone cannot detect. For sufficiently small $r>0$, any packing beating the grid must contain **two distinct signed orientations** within $O(r)$ of upright. It must also have maximum inclination $b$ satisfying $b^2kr\gtrsim1$. With only two orientations, $b=O(r)$, so $kr^3\gtrsim1$. With three or more, the [unrestricted lower bound](square-packing.md#adding-squares-to-a-grid) gives the sharp order. [Proof guide](../docs/wasted-space.md#adding-tiles-with-one-or-two-orientations)

**After subtracting the area bound.** Fix $0<\eta<2$ and let $n=k^2+m$ with $1\le m\le(2-\eta)k$. The [uniform additive gap](square-packing.md#the-uniform-additive-gap) sharpens the table above.

```math
s_2(n)-\sqrt n\asymp_\eta k^{-1/3},
\qquad s_3(n)-\sqrt n\asymp_\eta s(n)-\sqrt n\asymp_\eta k^{-2/5}.
```

The orders are unchanged if we replace $\sqrt n$ by $k+m/(2k)$.

### One tilt for all large grids

Fix $0<\alpha<2$ and a tolerance $0<\Delta<1-\alpha/2$. **One angle $\theta$ works for the entire range.** Using upright squares and squares tilted by $\theta$, one can pack

```math
k^2+\lfloor\alpha k\rfloor\quad\text{tiles at side}\quad
k+h<k+\alpha/2+\Delta
\qquad\left(k\ge\left\lceil\frac{27}{2\Delta^3}\right\rceil\right).
```

The [two bands](goebel-packings.md#bounds-for-every-tile-count) keep their height, stack limit and tilt as $k$ grows. For rational inputs, one square root suffices to compute both tilt coordinates. For example, $\alpha=1/2$ and $\Delta=1/10$ give $h=242173/691924<0.35$ for every grid from 13,500 onward.

For fixed $\alpha$ as $\Delta$ tends to zero, the least starting grid has order $\Delta^{-3}$ with this common pair requirement. Allowing a different pair for each grid gives the same order. With three or more orientations the order drops to $\Delta^{-5/2}$. The constant $27/2$ is sufficient and may be improvable.

[Paper](../papers/extra-squares-and-a-fixed-tilt.pdf#page=3) · [Lean construction](../SquarePacking/Finite/Goebel/FixedTilt.lean#L55) · [Starting grids](../SquarePacking/Finite/GridCutoffs.lean#L88) · [Exact parameter calculator](../verification/external/orientations/README.md#one-common-tilt)

### Tilted rows below three fifths

Place a strip of tilted rows along the left edge of the grid and another across the top. At $k=46$ their bounding rectangles overlap. Reflecting one strip fits **2,127 squares** in side $46+43/\sqrt{10}-13$ using three orientations. From $k=47$ the rectangles can be separated. Turning the second strip by a quarter turn preserves the first strip's orientation, so one tilt suffices alongside the upright squares.

![At 46 the two strips have opposite tilts. At 47 a quarter turn keeps the tilt and gives 2,220 squares. Enlargements show how the strips meet.](../docs/assets/tilted-rows.svg)

The table gives packings of $k^2+r$ squares at side $k+h$. Each starting grid works for every larger integer $k$. The listed starts are sufficient bounds.

| Extra squares $r$ | Start | Slopes besides upright | Offset $h$ |
| --- | ---: | --- | --- |
| $\lfloor k/4\rfloor$ | 47 | $1/3$ | $43/\sqrt{10}-13<0.598$ |
| $\lfloor k/4\rfloor$ | 68 | $1/4$ | $89/\sqrt{17}-21<0.586$ |
| $\lfloor k/2\rfloor$ | 165 | $1/5$ | $(121\sqrt{26}-614)/5<0.597$ |
| $\lfloor k/2\rfloor$ | 175 | $1/4$ | $89/\sqrt{17}-21<0.586$ |
| $k$ | 6095 | At most two of $1/15,1/16,1/17$ | $<3/5$ |
| $k$ | 6187 | $1/15$ | $3166/\sqrt{226}-210<3/5$ |

**Why 165 works with a single tilt.** Each tilted row of 31 squares spans width $6\sqrt{26}$. The offset in the table leaves a little extra room at the ends. At nominal length 136 it fits a 127th row. Four short strips then cover $165\le k\le174$. Extending both strips by ten adds at least six extra squares beyond the grid growth, while the target rises by five.

If the tilt may vary with $k$, averaging the column counts at the two ends gives **$W_2(k+3/5)<4k^{2/3}$ for every integer $k\ge1$**. The [closed formula for the number of extra squares](../docs/wasted-space.md#averaging-the-ends-of-tilted-rows) also works at a strictly smaller side.

[Paper](../papers/tilted-rows-above-a-square-grid.pdf) · [All 13 parameter choices](../papers/tilted-rows-above-a-square-grid.pdf#page=4) · [Strip and join](../SquarePacking/Finite/TiltedRows/Join.lean#L43) · [Exact checks and coordinates](../verification/external/tilted-rows/)

### One extra tile below the half-unit threshold

The same two orientations work for every integer $k\ge42$ at a side strictly below $k+1/2$.

```math
s_2(k^2+1)\le k+0.488224<k+\frac12.
```

At $k=42$, the [rational certificate `o39`](../verification/external/goebel/README.md#one-extra-square) packs 1,765 squares in 49 rectangular blocks at side $1327757/31250=42.488224$. It uses upright squares and one tilt. The layout is Hakan Karakuş's rational adaptation of a [Hajba–Ellsworth construction](https://kingbird.myphotos.cc/packing/square-1765.svg).

To pass from $k$ to $k+1$, add an upright column of $k$ squares on the right and a row of $k+1$ across the top. This [adds exactly $2k+1$ tiles](../SquarePacking/Finite/Goebel/Composition.lean#L79) while increasing the side by one. Thus the first grid size beating the half-unit threshold with two orientations is at most 42. [Lean induction](../SquarePacking/Finite/Goebel/Upper.lean#L178)

## How many tiles must turn?

Suppose $E\le C L^{3/5}$ and $\mathrm{dist}(L,\mathbb Z)\ge\delta>0$. Even with arbitrarily many orientations, [both populations occur in the same packing](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L183). Each scale means an interval between two fixed positive multiples of the displayed inclination. Constants may depend on $C,\delta$.

| Inclination scale | Required count | General upper bound in the interval |
| --- | --- | --- |
| $L^{-2/5}$ | $\Omega(L^{9/5})$ | $O(L^{9/5})$ |
| $L^{-1/5}$ | $\Omega(L^{6/5})$ | $O(L^{3/2})$ |

In particular, at half-integer sides at least a constant times $L^{9/5}$ tiles must turn.

The [same two counts hold uniformly above a grid](../SquarePacking/WastedSpace/TiltScales/Near.lean#L63) at $L=k+r$, $0<r\le1/2$, if $N>k^2$ and $E\le C L^{3/5}$. If $r=O(k^{-2/5})$, a packing with [exactly one extra tile](../SquarePacking/WastedSpace/TiltScales/Near.lean#L114) already satisfies the waste bound by area. The condition $N>k^2$ matters because an upright grid can also meet the waste bound for small $r$.

### Counts with two or three orientations

Away from integers, order the signed orientations by increasing inclination and let $N_i$ count tiles using orientation $i$. In both cases below the least inclination is $O(L^{-1/2})$ and $N_2\le L^2-N_1\le2N_2$.

| Orientations and waste | Second orientation | Third orientation |
| --- | --- | --- |
| [Two](../docs/wasted-space.md#counting-the-two-orientations), $E=O(L^{2/3})$ | $\Theta(L^{5/3})$ tiles at scale $L^{-1/3}$ | None |
| [Three](../docs/wasted-space.md#counting-the-three-orientations), $E=O(L^{3/5})$ | $\Theta(L^{9/5})$ tiles at scale $L^{-2/5}$ | $\Omega(L^{6/5})$ to $O(L^{7/5})$ tiles at scale $L^{-1/5}$ |

**Matching examples.** Choose any $Z$ between $L^{6/5}$ and $L^{7/5}$. For every sufficiently large real $L$, there is a three-orientation packing with $E=O(L^{3/5})$, $N_2\asymp L^{9/5}$ and $Z/12\le N_3\le80Z$. Replacing a rectangle of upright tiles by stacks at the larger tilt changes the count without introducing a new angle. The same range is possible with [exactly $k^2+1$ tiles](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L211) at $L=k+2000k^{-2/5}$. These examples leave the counts in exact maximizers open.

### The upper tail

Write $T(x)$ for the number of tiles of inclination at least $x$. For $E\le C L^{3/5}$, with no condition on the fractional part,

```math
T(x)\lesssim_C L^{6/5}x^{-3/2},
\qquad L^{-2/5}\le x\le\pi/4.
```

For each chosen $x$ in this range, a packing with at most five orientations attains the bound up to a constant factor even counting only tiles of inclination exactly $x$. Choosing $x$ to equal the original staircase tilt $\gamma\asymp L^{-1/5}$ gives $\Theta(L^{3/2})$ such tiles with at most four orientations.

### When a fourth inclination is necessary

If $T(x)$ reaches the upper order for sufficiently small $x$ in this range, at least order $L^{3/5}x^{-3/2}$ tiles must have inclination comparable to $\sqrt{x}$. At $x=L^{-1/5}$ this forces $\Omega(L^{9/10})$ tiles at scale $L^{-1/10}$, for every fractional part of $L$. These tiles, the two [required populations](#how-many-tiles-must-turn) and a nearly upright tile give four distinct inclinations. This applies both away from integers and in the above-grid range just described.

## Sharp counts at several thresholds

How many orientations suffice to attain the upper tail at several thresholds **in the same packing**? Fix a finite set $\mathcal B\subset(0,2/5]$. Require $E=O(L^{3/5})$ and

```math
T(L^{-\beta})\asymp L^{6/5+3\beta/2}
\qquad(\beta\in\mathcal B).
```

For all sufficiently large sides a fixed positive distance from the integers, the **minimum number of signed orientations** is

```math
1+\left|\lbrace2/5,1/5\rbrace\cup\mathcal B\cup\lbrace\beta/2:\beta\in\mathcal B\rbrace\right|.
```

The same minimum holds with exactly $k^2+1$ tiles at $L=k+Dk^{-2/5}$ for every fixed $D\ge2000$ and sufficiently large $k$. The choice $D=2000$ works for every fixed finite target set. The starting size and the constants in the counts may depend on the set. Angles can vary with the side.

Each target $\beta$ forces inclinations at scales $L^{-\beta}$ and $L^{-\beta/2}$. The two mandatory scales are always present, and one nearly upright tile accounts for the extra orientation. When two exponents coincide, the construction reuses the same signed angle.

| Target exponents | Exponents beyond the mandatory pair | Minimum orientations |
| --- | --- | ---: |
| $2/5$ | None | 3 |
| $1/5$ | $1/10$ | 4 |
| $1/3$ | $1/3,1/6$ | 5 |
| $1/3,1/6$ | $1/3,1/6,1/12$ | 6 |
| $1/3,1/4$ | $1/3,1/6,1/4,1/8$ | 7 |

With $m\ge3$ orientations, the **maximum number of distinct fixed exponents is $m-2$**. The unique maximizing set consists of the first $m-2$ terms of $2/5,1/5,1/10,\ldots$. Each successive halving reuses one scale and costs just one new orientation. [Theorem 12 and Corollary 13](../papers/tilt-scales-and-one-extra-square.pdf#page=22) · [Proof guide](../docs/wasted-space.md#sharp-counts-at-several-thresholds)

[Tilt scales and one extra square](../papers/tilt-scales-and-one-extra-square.pdf) · [LaTeX](../papers/tilt-scales-and-one-extra-square.tex) · [Signed weight checks](../verification/external/orientations/README.md#signed-tile-margin)

## Prescribing the limiting counts

One family of packings can be sharp at **every rational exponent** in $(0,2/5]$ and have normalized counts tending to zero at every irrational exponent. More generally, the positive limits can occur on any at most countable set. The orientation cap can tend to infinity arbitrarily slowly.

For a family with $E\le C L^{3/5}$, write

```math
c_\beta=\liminf_{L\to\infty}\frac{T(L^{-\beta})}{L^{6/5+3\beta/2}},
\qquad 0<\beta\le 2/5.
```

A nonnegative profile occurs for some finite $C$ **if and only if**

```math
K=\sum_{0<\beta\le 2/5}\sqrt{c_\beta}<\infty.
```

The sum is the supremum over finite subsets. The construction gives ordinary limits at every exponent along all large real sides. If $K\le1/100$, the same limits are possible with exactly $k^2+1$ tiles at $L=k+Dk^{-2/5}$ for any fixed $D\ge2000$.

**A common coefficient.** For $q$ prescribed exponents, assigning $(100q)^{-2}$ to each and zero elsewhere works with at most $3+2q$ orientations. For a sufficiently large fixed waste allowance, the best common lower coefficient has order **$q^{-2}$**. For the upper bound, a common coefficient $a$ contributes $q\sqrt a$ to the sum. The [bound on lower limits](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L42) keeps this sum bounded in terms of $C$ alone.

[Which tilt thresholds can be sharp together?](../papers/which-tilt-thresholds-can-be-sharp-together.pdf) · [LaTeX](../papers/which-tilt-thresholds-can-be-sharp-together.tex) · [Proof guide](../docs/wasted-space.md#prescribing-the-limiting-counts)

## Verification

The tables link the results on this page to their Lean proofs. The [paper index](../papers/README.md) lists the working manuscripts. The [finite checks](../verification/external/orientations/README.md) test examples of staircase blocks, signed margins and compression constructions independently. No Lean theorem depends on those examples.

[Run the checks](../docs/verification.md#orientations-and-tilt) · [Lean library](../docs/lean.md) · [Unrestricted waste estimates](../docs/wasted-space.md)

For [upright squares and diamonds](#upright-squares-and-diamonds), Lean proves the [waste inequality](../SquarePacking/Finite/Diamonds.lean#L34) given the geometric estimates and constructs the [smaller replacement](../SquarePacking/Finite/Diamonds.lean#L88) given the waste and fractional-part bounds. The transitions, empty patches and periodic test remain manuscript proofs under review. The [near-grid bound](../SquarePacking/Finite/Diamonds.lean#L106) is unconditional.

### Waste and minimum side

| Result | Lean proofs |
| --- | --- |
| Staircase construction | [Two layers](../SquarePacking/WastedSpace/Staircase/) · [Repeating blocks](../SquarePacking/WastedSpace/Staircase/Ends.lean) · [Assembling bands](../SquarePacking/WastedSpace/Staircase/Bands.lean) |
| Waste upper bounds | [$W_2(L)\le36L^{2/3}$](../SquarePacking/WastedSpace/Orientations.lean#L115) for $L\ge4000000^3$ and [$W_3(L)\le1800L^{3/5}$](../SquarePacking/WastedSpace/Orientations.lean#L125) for $L\ge2000^5$ |
| Uniform additive gaps | [Above-grid waste](../SquarePacking/WastedSpace/AboveGridWaste.lean#L89) · [Prescribed counts](../SquarePacking/Finite/UniformGap.lean#L156) |
| One tilt for all large grids | [Common stack parameters](../SquarePacking/Finite/Goebel/Variable.lean#L70) · [Explicit tilt](../SquarePacking/Finite/Goebel/FixedTilt.lean#L55) · [Cutoff orders](../SquarePacking/Finite/GridCutoffs.lean#L88) |
| One extra tile for $k\ge42$ | [Rational packing at 42](../verification/external/goebel/README.md#one-extra-square) · [Repeated upright borders](../SquarePacking/Finite/Goebel/Composition.lean#L111) · [Bound for the same pair of angles](../SquarePacking/Finite/Goebel/Upper.lean#L178) |
| Upper bounds for prescribed counts | [Two orientations](../SquarePacking/Finite/Goebel/Upper.lean#L66) · [Above a grid](../SquarePacking/Finite/Goebel/Upper.lean#L72) · [Strict half-unit bound](../SquarePacking/Finite/Goebel/Upper.lean#L92) · [Three orientations](../SquarePacking/Finite/Goebel/Upper.lean#L164) |
| Waste away from integers | [One orientation](../SquarePacking/WastedSpace/Chords.lean#L105) · [Two orientations](../SquarePacking/WastedSpace/TwoOrientationLower.lean#L110) · [Three or more](../SquarePacking/WastedSpace/Orientations.lean#L150) |
| Lower bounds | [Signed chords](../SquarePacking/WastedSpace/Chords/Obstruction.lean#L119) · [Two freely chosen orientations](../SquarePacking/WastedSpace/TwoOrientationLower.lean#L86) · [Gap above zero](../SquarePacking/WastedSpace/FixedOrientations.lean#L74) |
| Fixed finite list | [Fixed fractional part](../SquarePacking/WastedSpace/FixedOrientations.lean#L146) · [Uniform bound above the grid count](../SquarePacking/WastedSpace/FixedOrientations/Improvement.lean#L26) · [Smaller packing with one free tilt](../SquarePacking/WastedSpace/FixedOrientations/Improvement.lean#L55) |
| Two orientations near integers | [Bounds above $k$](../SquarePacking/WastedSpace/TwoOrientationAbove.lean#L79) · [Bounds below $k$](../SquarePacking/WastedSpace/TwoOrientationBelow.lean#L63) · [Construction above](../SquarePacking/WastedSpace/TwoOrientations.lean#L22) · [Construction below](../SquarePacking/WastedSpace/TwoOrientations.lean#L94) |
| Deletions with two orientations | [Strict compression](../SquarePacking/WastedSpace/TwoOrientationBelow.lean#L100) · [Prescribed counts for $0\le m\le k$](../SquarePacking/WastedSpace/TwoOrientationBelow.lean#L138) |
| Noninteger optima | [Attainment](../SquarePacking/WastedSpace/NonintegerOptima/Sides.lean#L58) · [Exact criterion](../SquarePacking/WastedSpace/NonintegerOptima/Optimal.lean#L49) · [Three inclinations](../SquarePacking/WastedSpace/NonintegerOptima/Exceptions.lean#L110) · [Tiles outside any pair](../SquarePacking/WastedSpace/NonintegerOptima/Exceptions.lean#L70) |
| Improving a two-orientation packing | [Construction](../SquarePacking/WastedSpace/NonintegerOptima/Upper.lean#L106) · [Relative bound](../SquarePacking/WastedSpace/NonintegerOptima/Upper.lean#L129) · [Gain in count and side](../SquarePacking/WastedSpace/NonintegerOptima/Comparison.lean#L104) · [Side savings](../SquarePacking/WastedSpace/NonintegerOptima/Savings.lean#L63) · [Both signs allowed](../SquarePacking/WastedSpace/NonintegerOptima/Height.lean#L182) |

### Shrinking and enlarging grids

| Result | Lean proofs |
| --- | --- |
| Three orientations | [Both bounds](../SquarePacking/WastedSpace/CompressionAngles/Three.lean#L56) · [Three inclinations](../SquarePacking/WastedSpace/CompressionAngles/Lower.lean#L96) · [$D_3(k)\le150 k^{2/5}$](../SquarePacking/WastedSpace/CompressionAngles/Three.lean#L20) for $k\ge10^{15}$ |
| Four orientations | [Both bounds](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78) · [$D_4(k)\le18000 k^{3/8}$](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33) for $k\ge10^{32}$ · [Unrestricted lower bound](../SquarePacking/Deficiency.lean#L23) |
| Counts under compression | [Four populations](../SquarePacking/WastedSpace/CompressionAngles/Populations.lean#L19) · [Tiles outside short lists](../SquarePacking/WastedSpace/CompressionAngles/Populations.lean#L82) · [Nested lists](../SquarePacking/WastedSpace/CompressionAngles/Lists.lean#L48) · [Matching construction](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33) |
| When three orientations force side $k$ | [Exact interval](../SquarePacking/WastedSpace/CompressionAngles/Interval.lean#L55) · [Exceptions](../SquarePacking/WastedSpace/CompressionAngles/Populations.lean#L146) · [Four inclinations in every optimum](../SquarePacking/WastedSpace/CompressionAngles/Interval.lean#L110) |
| Adding tiles | One orientation ([lower](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean#L128), [upper](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean#L145)) · Two ([lower](../SquarePacking/WastedSpace/OrientationThreshold.lean#L21), [upper](../SquarePacking/WastedSpace/OrientationThreshold.lean#L121)) · Three or more ([lower](../SquarePacking/WastedSpace/GridThreshold.lean#L437), [upper](../SquarePacking/WastedSpace/OrientationThreshold.lean#L162)) |
| Tilted rows | [Fixed slopes from 47 and 165](../SquarePacking/Finite/TiltedRows/Repeat.lean#L89) · [Averaging](../SquarePacking/Finite/TiltedRows/Average.lean#L79) · [Waste](../SquarePacking/Finite/TiltedRows/Envelope.lean#L146) · [External arithmetic, initial boards and the corner at 46](../verification/external/tilted-rows/) |
| Beating the grid | [Grid interval for one orientation](../SquarePacking/WastedSpace/OrientationThreshold.lean#L60) · [Grid interval for two](../SquarePacking/WastedSpace/OrientationThreshold.lean#L69) · [Two small orientations](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean#L80) · [Largest inclination](../SquarePacking/WastedSpace/OrientationThreshold/Cap.lean#L23) |
| Signed weight | [Explicit margin](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L60) for $0<\varepsilon\le1/200$ and $\alpha\le1/100$ under the stated centre conditions. The [summed bounds](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L116) use the weak sign for the remaining placements with $\varepsilon,\alpha\le10^{-12}$. [Proof guide](../docs/wasted-space.md#the-explicit-tile-margin) |

### Tilt counts and limiting profiles

| Result | Lean proofs |
| --- | --- |
| Nonupright tiles | [Largest inclination](../SquarePacking/WastedSpace/TiltScales.lean#L31) · [Total count](../SquarePacking/WastedSpace/TiltCounts.lean#L101), giving $p^3\lesssim E^2(p+T_+)$ for $T_+$ nonupright tiles and $`p=L\,\mathrm{dist}(L,\mathbb Z)`$ |
| Required populations | [Two disjoint intervals](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L183) · [Proof guide](../docs/wasted-space.md#two-inclination-intervals) · [Two orientations](../SquarePacking/WastedSpace/TiltScales.lean#L189) · [Three orientations](../SquarePacking/WastedSpace/TiltScales/ThreeOrientations.lean#L76) |
| Above a grid | [Both counts](../SquarePacking/WastedSpace/TiltScales/Near.lean#L63) · For small $r$ and $kr^3$, [$\Omega(r^{-4})$ displaced tiles](../SquarePacking/WastedSpace/TiltScales/Obstruction.lean#L186) · [$\Omega(r^{-3/2})$ waste outside the slits](../SquarePacking/WastedSpace/TiltScales/OffSlit.lean#L94) · [Proof guide](../docs/wasted-space.md#tilted-tiles-above-a-grid) |
| Matching examples | [Three-orientation range](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L190) · [Prescribed totals](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L174) · [Five orientations](../SquarePacking/WastedSpace/TiltScales/TailSharpness.lean#L92) · [Four at the larger tilt](../SquarePacking/WastedSpace/TiltScales/TailSharpness.lean#L110) · [Proof guide](../docs/wasted-space.md#constructing-the-populations) |
| Upper tail | The [rectangle bound](../SquarePacking/WastedSpace/TiltCounts.lean#L168) gives $T(s^2)s^3\lesssim R^2$ for $R\ge\max(1,E)$, $s>0$ and $Rs^3\ge1$. Take $s=\sqrt{x}$ and $R=\max(1,C)L^{3/5}$. |
| Fourth inclination | [Scale $\sqrt{x}$](../SquarePacking/WastedSpace/TiltScales/Fourth.lean#L157) · [Count at $L^{-1/10}$](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L28) · [Away from integers](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L128) · [Above a grid](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L142) · [Proof guide](../docs/wasted-space.md#when-a-fourth-inclination-is-necessary) |
| Sharp counts at several thresholds | [Minimum away from integers](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L62) · [One extra tile](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L83) · [Unique maximizing set](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L100) |
| Prescribed limits | [Construction](../SquarePacking/WastedSpace/TailProfiles/Realize.lean) · [Countable supports](../SquarePacking/WastedSpace/TailProfiles/Supports.lean) · [Rational exponents](../SquarePacking/WastedSpace/TailProfiles/Examples.lean#L18) · [Common coefficient](../SquarePacking/WastedSpace/TailProfiles/Examples.lean#L45) |
| Necessity and equivalence | [Diagonal estimate](../SquarePacking/WastedSpace/TailProfiles/Diagonal.lean#L28) · [Separated tails](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L37) · [Lower limits](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L42) · [Full criterion](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L56) |
