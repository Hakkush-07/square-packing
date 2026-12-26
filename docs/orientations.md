# Orientations and tilt in square packing

[All results](../README.md#results) · [Notation](notation.md) · [I. Number of orientations](#part-i-how-many-orientations-are-necessary) · [II. Tilt counts](#part-ii-how-many-tiles-must-tilt-and-by-how-much) · [Open questions](#open-questions) · [Verification](#verification)

**How many angles does a tight packing need?** At half-integer sides, **three orientations** suffice to match the unrestricted order of waste. Three also suffice for the side increase needed to add one tile to a grid. Shrinking the grid with the fewest deletions up to a constant factor takes **four**.

An **orientation** is a signed angle modulo a quarter turn. Its **inclination** $\alpha_Q$ is the absolute value of the representative in $[-\pi/4,\pi/4)$. Thus $+\theta$ and $-\theta$ give two orientations but one inclination when $0<\theta<\pi/4$.

<a id="theorems"></a>

## Part I. How many orientations are necessary?

For $N$ unit squares packed at side $L$, the waste is $E=L^2-N$. With at most $j$ freely chosen orientations, write $W^{(j)}(L)$ for the minimum waste and $s^{(j)}(N)$ for the minimum side. For unrestricted packings write $W(L)$ and $s(N)$.

For a positive integer $k$, let $D^{(j)}(k)$ be the fewest deletions from a $k\times k$ grid that allow the remaining tiles to fit at a side strictly below $k$ with at most $j$ orientations. We may rearrange every tile and choose the angles afresh for each packing.

<a id="waste-minimum-side-and-grid-thresholds"></a>

Each entry gives the order up to constant factors as $k$ grows. **Bold** marks the first number of orientations that attains the unrestricted order.

| Quantity | Two orientations | Three orientations | Four or more |
| --- | :---: | :---: | :---: |
| [Waste at a half-integer side](#the-cost-of-limiting-orientations) $W^{(j)}(k+1/2)$ | $k^{2/3}$ | **$\boldsymbol{k^{3/5}}$** | $k^{3/5}$ |
| [Side increase for one extra tile](#adding-tiles-to-a-grid) $s^{(j)}(k^2+1)-k$ | $k^{-1/3}$ | **$\boldsymbol{k^{-2/5}}$** | $k^{-2/5}$ |
| [Deletions for strict compression](#strict-compression) $D^{(j)}(k)$ | $k^{1/2}$ | $k^{2/5}$ | **$\boldsymbol{k^{3/8}}$** |

**Does the same number of angles attain the exact optimum?** Matching the order allows a constant factor. Exact optimality requires $s^{(j)}(n)=s(n)$. For all sufficiently large $n$, [two orientations suffice exactly when the optimum side is an integer](#noninteger-optima). There are entire [intervals of tile counts](#when-four-orientations-beat-three) where every optimum needs at least four distinct inclinations.

[Waste](#the-cost-of-limiting-orientations) · [All tile counts](#upper-bounds-for-every-tile-count) · [Near integers](#two-orientations-near-integers) · [Shrinking and enlarging a grid](#shrinking-and-enlarging-a-grid) · [Exact optima](#noninteger-optima) · [Fixed angles](#a-fixed-set-of-angles)

### The cost of limiting orientations

Suppose $\mathrm{dist}(L,\mathbb Z)\ge\delta$ for a fixed $0<\delta\le1/2$. As $L$ grows, the minimum waste has the following orders.

| Available orientations | Minimum waste | One choice attaining the order |
| --- | --- | --- |
| One | $\Theta_\delta(L)$ | Upright grid |
| Two | $\Theta_\delta(L^{2/3})$ | Grid and one tilt of order $L^{-1/3}$ |
| Three or more | $\Theta_\delta(L^{3/5})$ | Grid and tilts $-\theta,+\gamma$ with $\theta\asymp L^{-2/5}$ and $\gamma\asymp L^{-1/5}$ |

The upper bounds hold for all sufficiently large real $L$. The lower bounds allow every angle to depend on $L$. For fixed $0<r<1$, the ratio $W^{(2)}(k+r)/W(k+r)$ therefore grows like $k^{1/15}$. At integer sides a grid has zero waste.

#### Why two orientations cost more

Write $`p=L\,\mathrm{dist}(L,\mathbb Z)`$. For one orientation a [chord argument](../SquarePacking/WastedSpace/Chords.lean#L122) gives $E\gtrsim p$. With two orientations it gives $bp\lesssim E$, where $b$ is the largest inclination. For small $b$ a [Fourier estimate](../SquarePacking/WastedSpace/BoundedTilt/Energy.lean#L68) gives $p\lesssim E+bE^2$. Combining the inequalities yields $E\gtrsim\min\lbrace p,p^{2/3}\rbrace$. If $b$ is bounded away from zero the chord bound alone suffices.

#### How the third orientation helps

[Bui and McClenagan](wasted-space.md#the-cost-of-half-a-unit-in-square-packing) obtained the unrestricted upper bound $O(L^{3/5})$. Hakan Karakuş’s construction adapts McClenagan’s alternating staircases to achieve that order with just three orientations.

Place an integer grid in a corner and fill the two remaining bands with parallel stacks. A quarter turn lets the second band reuse the tilt of the first. For bands of width $h$, the stacks lose $O(L/\sqrt h)$ area. Filling the ends with upright cells costs $O(h)$, giving $h\asymp L^{2/3}$ for two orientations. Two staircase layers reduce the cost of the ends to $O(h^{3/4})$. Balancing the costs now gives $h\asymp L^{4/5}$ and waste $O(L^{3/5})$.

![A block of 2,041 squares. Teal squares have the same inclination in both layers. In the enlarged rows, the line through the starting vertices changes slope.](assets/three-orientation-block.svg)

The block shown has 2,041 tiles, with $q=8$ and width offset $1/2$ in the [exact check](../verification/external/orientations/README.md#staircase-blocks). The dots mark the starting vertices. In the upper layer the next tile advances one unit along its edge and slides a little in the perpendicular direction. This changes the slope of the row of starting vertices while preserving the tile orientation. The row count resets the output width to the interval needed by the next block.

[Three orientations suffice for optimal-order square packing](../papers/three-orientations-suffice-for-optimal-order-square-packing.pdf) · [LaTeX](../papers/three-orientations-suffice-for-optimal-order-square-packing.tex) · [Block checks](../verification/external/orientations/README.md#staircase-blocks)

#### Upper bounds for every tile count

An upright grid and two bands sharing a single tilt give $s^{(2)}(N)<\sqrt N+1/2$ for **every $N\ge10000$**. Allowing the stack height to depend on $N$ gives the first bound below. The second follows by combining it with the three-orientation waste estimate.

```math
s^{(2)}(N)-\sqrt N\le \frac{3}{(2\sqrt N)^{1/3}},
\qquad
s^{(3)}(N)-\sqrt N\le \frac{1000}{N^{1/5}}
\qquad(N\ge1).
```

The powers $N^{-1/6}$ and $N^{-1/5}$ are sharp as uniform orders. At $N=k^2+1$, the [one-extra-tile bounds](#adding-tiles-to-a-grid) have these orders, while $\sqrt{k^2+1}-k\le1/(2k)$. At perfect squares both gaps vanish.

[Choosing the stack height](goebel-packings.md#bounds-for-every-tile-count) · [Theorem 4](../papers/smaller-squares-for-goebel-packings.pdf#page=6) · [Lean proof of sharpness](../SquarePacking/Finite/Goebel/Sharp.lean#L52)

### Two orientations near integers

For large integers $k$ and $0<r\le1/2$ the two sides have different transition scales. The implied constants are uniform in $r$.

| Side | Minimum waste with at most two orientations | Where the terms balance |
| --- | --- | --- |
| $k+r$ | $\asymp\min\lbrace kr,k^{2/3}\rbrace$ | $r=k^{-1/3}$ |
| $k-r$ | $\asymp\max\lbrace \sqrt k,(k^2r)^{1/3}\rbrace$ | $r=k^{-1/2}$ |

#### Above the integer

The sign of the transported phase forces nearly a full turn on most lines once the waste is much smaller than $kr$. A second proof in Lean uses the [summed signed estimate](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L155) for very small $r$. If $E$ is smaller than a sufficiently small multiple of $kr$, at least $kr$ extra tiles fit and the chord bound gives $b\lesssim E/k$. The signed estimate charges the extra count to $809r$ times the angular energy $A$, so $k\le809A$. The bound $A\lesssim E+bE^2$ now gives $E\gtrsim k^{2/3}$. For larger $r$ the estimate away from integers applies.

#### Below the integer

Even a tiny shortfall prevents a horizontal line from crossing $k$ full tile widths. For $L=k-r$, Lean combines the [middle-height chord count](../SquarePacking/WastedSpace/TwoOrientationBelow/Sections.lean) with a [weighted Fourier estimate](../SquarePacking/WastedSpace/TwoOrientationBelow/Separation.lean#L112). For sufficiently large $k$ they give [two inequalities](../SquarePacking/WastedSpace/TwoOrientationBelow/Height.lean#L216) for every packing with at most two orientations,

```math
L\lesssim E^2,\qquad rL\lesssim E+E^3/L.
```

The first forces $E\gtrsim\sqrt k$ for every positive shortfall. Multiplying the second by $L$ and using the first gives $rk^2\lesssim E^3$. The second term dominates for $r>k^{-1/2}$.

**Matching construction.** Set $u=\max\lbrace \sqrt{k},(k^2r)^{1/3}\rbrace$ and $n=\lceil u\rceil$. Use an upright core of side $k-n$ and bands of height $h=n-r$. A stack of $n$ squares tilted by $\theta$ has height $n\cos\theta+\sin\theta$. To fit it exactly, solve $h^2(1+t^2)=(n+t)^2$ with $t=\tan\theta>0$. The [short-stack proof](../SquarePacking/WastedSpace/Staircase/Short.lean) finds a solution with $t\le16u/k$ for all sufficiently large $k$. Both the cost of the stacks, $O(kt)$, and the cost of filling the ends, $O(h)$, are then $O(u)$.

#### Deleting tiles from the grid

With two orientations, shrinking a $k\times k$ grid requires $\Theta(\sqrt k)$ deletions. The same order holds if one direction must be upright. For unrestricted orientations the corresponding order is [$k^{3/8}$](grid-deficiency.md#the-cost-of-shrinking-a-perfectly-tiled-square). More generally, uniformly for integers $1\le m\le k$,

```math
s^{(2)}(k^2-m)^2-(k^2-m)\asymp
\min\lbrace m,\max\lbrace\sqrt k,(km)^{1/3}\rbrace\rbrace.
```

[Two-orientation square packing near integers](../papers/two-orientation-square-packing-near-integers.pdf) · [LaTeX](../papers/two-orientation-square-packing-near-integers.tex)

### Shrinking and enlarging a grid

#### Strict compression

With freely rotating tiles the [first deletion count that permits compression](grid-deficiency.md) is $D(k)=c^\ast(k)+1$. With a limit on orientations, each new tilt lets the construction save space in a different part of the packing.

| Available orientations | Deletions $D^{(j)}(k)$ | Angles in the construction |
| --- | --- | --- |
| Two | $\Theta(k^{1/2})$ | Grid and parallel stacks |
| Three | $\Theta(k^{2/5})$ | Add a common tilt for the end columns |
| Four or more | $\Theta(k^{3/8})$ | Add one tilt for the walls |

Sungjoon Ryu’s construction and Hakan Karakuş’s lower bound give the [unrestricted order](grid-deficiency.md#the-cost-of-shrinking-a-perfectly-tiled-square). The [four-orientation construction](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33) attains it. Three orientations require a factor of order $k^{1/40}$ more deletions. This lower bound still holds if **both signs** of each of three inclinations are allowed.

**Where the fourth angle saves tiles.** With three orientations, a single column tilt serves all four ends of the bands. Rounding the upright rows separately can still waste too much. The [fourth angle](../papers/how-many-orientations-does-strict-compression-need.pdf#page=6) lets many rows share an aligned cut and fills the thin regions along the walls.

At the optimal deletion order, every packing has [four distinct groups of tiles](#four-simultaneous-tilt-counts) corresponding to the grid, stacks, columns and walls in the construction.

[How many orientations does strict compression need?](../papers/how-many-orientations-does-strict-compression-need.pdf) · [LaTeX](../papers/how-many-orientations-does-strict-compression-need.tex) · [Lower bound for three inclinations](../papers/how-many-orientations-does-strict-compression-need.pdf#page=2) · [Finite checks](../verification/external/orientations/README.md#strict-compression)

#### Adding tiles to a grid

How much must the side increase to fit $k^2+m$ squares? The [bounds for extra tiles](adding-squares.md#adding-several-squares) hold uniformly over integers $1\le m\le k$.

| Orientations | $s^{(j)}(k^2+m)-k$ |
| --- | --- |
| One | $\Theta(1)$ |
| Two | $\Theta(k^{-1/3}+m/k)$ |
| Three or more | $\Theta(k^{-2/5}+m/k)$ |

At side $k+r$, the exact maximum is $k^2$ throughout $0\le r<c$ with one orientation and $0\le r<c k^{-1/3}$ with two, for an absolute $c>0$. The two-orientation upper bound uses an upright grid and a single chosen tilt. The lower bound allows both angles to vary.

**Why the first extra tile matters.** The signed weight in *Tilt scales and one extra square* gives an obstruction that the waste estimate alone cannot detect. For sufficiently small $r>0$, any packing beating the grid must contain **two distinct signed orientations** within $O(r)$ of upright. It must also have maximum inclination $b$ satisfying $b^2kr\gtrsim1$. With only two orientations, $b=O(r)$, so $kr^3\gtrsim1$. With three or more, the [unrestricted lower bound](adding-squares.md#the-first-extra-square) gives the sharp order. [Proof for one and two orientations](../papers/tilt-scales-and-one-extra-square.pdf#page=12)

**Choosing the angles.** Here the orientations may depend on the grid size. This also applies to the [uniform gap above the area bound](adding-squares.md#the-uniform-additive-gap). For $1\le m\le(2-\eta)k$ with fixed $0<\eta<2$, that gap has order $k^{-1/3}$ with two orientations and $k^{-2/5}$ with three or more.

The [explicit constructions](adding-squares.md#explicit-constructions) give starting grid sizes when we choose the tilt in advance.

- <a id="one-extra-tile-below-the-half-unit-threshold"></a>[One extra tile](adding-squares.md#one-extra-tile-below-the-half-unit-threshold) fits at side $k+0.488224$ for every $k\ge42$ with one fixed tilt alongside upright tiles.
- <a id="tilted-rows-below-three-fifths"></a>[Tilted rows below $k+3/5$](adding-squares.md#tilted-rows-below-three-fifths) add $\lfloor k/4\rfloor$ tiles with opposite tilts at $k=46$. A single tilt alongside the grid suffices from $47$, and different choices add $\lfloor k/2\rfloor$ from $165$ or $k$ from $6187$.
- <a id="one-tilt-for-all-large-grids"></a>[One tilt for all large grids](adding-squares.md#one-tilt-for-all-large-grids) adds $\lfloor\alpha k\rfloor$ tiles below $k+\alpha/2+\Delta$ for every $k\ge27/(2\Delta^3)$ when $0<\alpha/2<\alpha/2+\Delta<1$.

### Noninteger optima

**When do two orientations give the exact minimum side?** For [all sufficiently large tile counts](../SquarePacking/WastedSpace/NonintegerOptima/Optimal.lean#L49) $n$,

```math
\boxed{s^{(2)}(n)=s(n)\quad\Longleftrightarrow\quad s(n)\in\mathbb Z}.
```

At an integer optimum the area bound guarantees enough grid cells. Now suppose $L=s(n)$ is noninteger and put $k=\lceil L\rceil$, $r=k-L$. Even counting opposite tilts together, every optimal packing has at least $cU(k,r)$ tiles outside **any two inclinations**, where $c>0$ is absolute and

```math
U(k,r)=\max\lbrace\sqrt k,(k^2r)^{1/3}\rbrace.
```

In particular, every large noninteger optimum uses **at least three inclinations**. The three signed angles $0,\theta,-\theta$ give only two inclinations. The proof gives no numerical cutoff for $n$.

#### A smaller square with more tiles

Take any noninteger side $L=k-r$ with $0<r<1$ and $k$ sufficiently large. Suppose a two-orientation packing holds $N>(k-1)^2$ squares. For an absolute $c>0$, three orientations fit at least $N+cU(k,r)$ tiles at side $L-cU(k,r)/k$. The construction gives a uniform bound for every shortfall $0<u\le 2$,

```math
W^{(3)}(k-u)\le6752\max\lbrace k^{3/7},k^{7/11}u^{4/11}\rbrace
\lesssim k^{-1/33}U(k,u).
```

The [two-orientation packing](../SquarePacking/WastedSpace/NonintegerOptima/Comparison.lean#L47) wastes at least a constant times $U(k,r)$. The third angle [fills rectangles of many widths](../papers/three-orientations-are-necessary-at-large-noninteger-optima.pdf#page=2) at the ends of the bands. The factor $k^{-1/33}$ tends to zero uniformly, so the recovered area pays for both the smaller side and the extra tiles. Allowing $u$ up to $2$ lets the improvement cross an integer.

**Side savings.** If the restricted minimum $L=s^{(2)}(n)$ is itself noninteger, take $k=\lceil L\rceil$ and $r=k-L$ at that side. The third orientation then saves the same order of side length as allowing arbitrary rotations,

```math
s^{(2)}(n)-s^{(3)}(n)\asymp s^{(2)}(n)-s(n)\asymp U(k,r)/k.
```

[Three orientations are necessary at large noninteger optima](../papers/three-orientations-are-necessary-at-large-noninteger-optima.pdf) · [LaTeX](../papers/three-orientations-are-necessary-at-large-noninteger-optima.tex) · [Counting the exceptions](../papers/three-orientations-are-necessary-at-large-noninteger-optima.pdf#page=8)

#### When four orientations beat three

There are intervals where **every optimum needs at least four inclinations**. For some absolute $c>0$ and all sufficiently large $k$, take any integer $m$ with $18000k^{3/8}\le m\le ck^{2/5}$ and put $n=k^2-m$. Then

```math
k-1<\sqrt n\le s(n)\le s^{(4)}(n)<s^{(3)}(n)=k.
```

The interval lies between the two deletion thresholds, $D^{(4)}(k)\le m<D^{(3)}(k)$. Four orientations allow strict compression, and the upright grid attains the best side possible with three.

Even if we allow both signs, any three inclinations miss at least $ck^{2/5}$ tiles in every packing below side $k$ in this interval. Indeed, discarding all $t$ tiles outside the chosen inclinations leaves a packing with $m+t$ deletions. The three-inclination bound forces $m+t\ge 2ck^{2/5}$ for a sufficiently small choice of $c$.

[Lean proof of the interval](../SquarePacking/WastedSpace/CompressionAngles/Interval.lean#L53) · [Four inclinations in every optimum](../SquarePacking/WastedSpace/CompressionAngles/Interval.lean#L108)

### A fixed set of angles

**Fix any finite list $S$ of orientations.** At every sufficiently large noninteger side $L$, any packing using only $S$ admits a strictly smaller square for the same tiles. The replacement uses the upright orientation and at most one freely chosen tilt. The threshold depends on $S$.

If every nonzero inclination is at least $\theta_0>0$, then at $L=k+r$, $0<r<1$, the projection bound limits the measure of heights meeting tilted tiles to $CE/\theta_0$. Almost every other horizontal line loses at least $r$, since its covered length is integral. Hence

```math
E\ge \frac{r\theta_0 L}{\theta_0+Cr}.
```

The key is to make this bound uniform in $r$. If $N\le k^2$, the grid at side $k$ already wins. If $N>k^2$, the [signed grid test](../SquarePacking/WastedSpace/OrientationThreshold/Test.lean#L208) forces some inclination in $(0,Dr]$ for small $r$. A fixed list has a positive gap above zero, so $r$ is bounded away from zero. The displayed estimate now gives $E\ge c_S L$ for a constant $c_S>0$.

In this second case the saving is at least **$c_S/4$** for all sufficiently large $L$. Reducing the side by $c_S/4$ costs at most $c_S L/2$ in area. The new packing wastes only $O(L^{2/3})$, so there is room for all $N$ squares. This covers [upright squares and diamonds](#upright-squares-and-diamonds) without giving a numerical cutoff.

[Proof of Theorem 3](../papers/smaller-squares-for-goebel-packings.pdf#page=6) · [Lean proof](../SquarePacking/WastedSpace/FixedOrientations/Improvement.lean#L55)

#### Upright squares and diamonds

**Partial Lean.** For the fixed pair $0^\circ,45^\circ$, the working manuscript proposes a numerical cutoff. Its geometric estimates are under review. Suppose every tile is upright or turned through $45^\circ$. Write $L=m+x$ with $m=\lfloor L\rfloor$ and $0<x<1$. The proposed estimates are

```math
N>m^2\;\Longrightarrow\;x>1/33,\qquad N>m^2\;\text{ and }\;L\ge32\;\Longrightarrow\;E>L/20.
```

The first estimate concerns every noninteger side. The proof counts transitions from upright tiles to diamonds on horizontal and vertical lines. Short gaps force empty triangles beside a tile. Counting those triangles off periodic strips gives the restriction on $x$ and then the linear waste bound.

These estimates would imply that for **$N\ge10^{12}$ with $s(N)$ noninteger**, every optimum contains a tile with inclination strictly between $0^\circ$ and $45^\circ$. Otherwise $L=s(N)\ge10^6$ and a grid with two tilted bands would fit the tiles at side $L-1/2000$.

Independently, the [variable-height construction](goebel-packings.md#bounds-for-every-tile-count) gives $m<s(m^2+j)\le s^{(2)}(m^2+j)<m+1/33$ for integers $m\ge10^6$ and $1\le j\le m/100$.

Lean proves the [waste inequality](../SquarePacking/Finite/Diamonds.lean#L34) given the geometric estimates and constructs the [smaller replacement](../SquarePacking/Finite/Diamonds.lean#L88) given the waste and fractional-part bounds. The [near-grid bound](../SquarePacking/Finite/Diamonds.lean#L106) and the [asymptotic theorem for freely chosen pairs](#noninteger-optima) are unconditional. For [Göbel packings](goebel-packings.md), explicit improvements start at much smaller counts.

[Working manuscript](../papers/upright-squares-and-diamonds.pdf) · [LaTeX](../papers/upright-squares-and-diamonds.tex) · [Conditional Lean estimates](../SquarePacking/Finite/Diamonds.lean)

<a id="tilt-counts"></a>

## Part II. How many tiles must tilt, and by how much?

A tile has inclination **at scale** $x$ if $ax<\alpha_Q\le bx$ for suitable fixed constants $0<a<b$. The **tail** $T(x)$ counts every tile with inclination at least $x$. A packing can have the required number of tiles near $x$ and still fall far short of the largest possible tail.

The table assumes waste $E=L^2-N=O(L^{3/5})$ except in the row on strict compression. For $0<\beta\le2/5$, call a threshold $x=L^{-\beta}$ **sharp** if $T(x)\asymp L^{6/5+3\beta/2}$. Away from integers we require $\mathrm{dist}(L,\mathbb Z)\ge\delta$ for a fixed $\delta>0$.

| Question | Result |
| --- | --- |
| [Which tilts are unavoidable?](#how-many-tiles-must-turn) | Away from integer sides, the same packing has $\Omega(L^{9/5})$ tiles at scale $L^{-2/5}$ and $\Omega(L^{6/5})$ at scale $L^{-1/5}$. |
| [Which tilts does strict compression require?](#four-simultaneous-tilt-counts) | With $O(k^{3/8})$ deletions, a packing below side $k$ needs four groups, from nearly upright tiles to tiles at scale $k^{-1/8}$. |
| [How many tiles can tilt by at least $x$?](#the-upper-tail) | $T(x)\lesssim L^{6/5}x^{-3/2}$ for $L^{-2/5}\le x\le\pi/4$. For each $x$, at most five orientations suffice to attain this order. |
| [When is a fourth inclination necessary?](#when-a-fourth-inclination-is-necessary) | Away from integers, a sharp count at $L^{-1/5}$ forces another group at scale $L^{-1/10}$. |
| [How many thresholds can be sharp together?](#sharp-counts-at-several-thresholds) | Away from integers, the maximum for $m\ge3$ orientations is $m-2$ fixed exponents. Only the first $m-2$ terms of $2/5,1/5,1/10,\ldots$ attain this maximum. |
| [Which limiting counts can coexist?](#prescribing-the-limiting-counts) | A nonnegative profile of normalized lower limits $c_\beta$ occurs exactly when $\sum_\beta\sqrt{c_\beta}<\infty$. The positive limits can occur on any finite or countably infinite set of exponents. |

### How many tiles must turn?

Suppose $E\le C L^{3/5}$ and $\mathrm{dist}(L,\mathbb Z)\ge\delta>0$. Even with arbitrarily many orientations, [both populations occur in the same packing](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L183). Constants may depend on $C,\delta$.

| Inclination scale | Required count | General upper bound in the interval |
| --- | --- | --- |
| $L^{-2/5}$ | $\Omega(L^{9/5})$ | $O(L^{9/5})$ |
| $L^{-1/5}$ | $\Omega(L^{6/5})$ | $O(L^{3/2})$ |

In particular, at half-integer sides at least a constant times $L^{9/5}$ tiles must turn.

<a id="tilted-tiles-above-a-grid"></a>
The [same two counts hold uniformly above a grid](../SquarePacking/WastedSpace/TiltScales/Near.lean#L63) at $L=k+r$, $0<r\le1/2$, if $N>k^2$ and $E\le C L^{3/5}$. If $r=O(k^{-2/5})$, a packing with [exactly one extra tile](../SquarePacking/WastedSpace/TiltScales/Near.lean#L114) already satisfies the waste bound by area. The condition $N>k^2$ matters because an upright grid can also meet the waste bound for small $r$. [Proof above the grid](../papers/tilt-scales-and-one-extra-square.pdf#page=18)

#### Counts with two or three orientations

Away from integers, order the signed orientations by increasing inclination and let $N_i$ count tiles using orientation $i$. In both cases below the least inclination is $O(L^{-1/2})$ and $N_2\le L^2-N_1\le2N_2$.

| Orientations and waste | Second orientation | Third orientation |
| --- | --- | --- |
| [Two](../SquarePacking/WastedSpace/TiltScales.lean#L189), $E=O(L^{2/3})$ | $\Theta(L^{5/3})$ tiles at scale $L^{-1/3}$ | None |
| [Three](../SquarePacking/WastedSpace/TiltScales/ThreeOrientations.lean#L76), $E=O(L^{3/5})$ | $\Theta(L^{9/5})$ tiles at scale $L^{-2/5}$ | $\Omega(L^{6/5})$ to $O(L^{7/5})$ tiles at scale $L^{-1/5}$ |

<a id="constructing-the-populations"></a>
**Matching examples.** Choose any $Z$ between $L^{6/5}$ and $L^{7/5}$. For every sufficiently large real $L$, there is a three-orientation packing with $E=O(L^{3/5})$, $N_2\asymp L^{9/5}$ and $Z/12\le N_3\le80Z$. Replacing a rectangle of upright tiles by stacks at the larger tilt changes the count without introducing a new angle.

The [prescribed-count construction](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L173) works whenever $1840L^{3/5}\le L^2-N\le5000L^{3/5}$ for sufficiently large $L$. In particular, it works with [exactly $k^2+1$ tiles](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L210) at $L=k+2000k^{-2/5}$. These examples leave the counts in exact maximizers open.

#### Four simultaneous tilt counts

For [strict compression](#strict-compression), suppose $n$ tiles fit at a side strictly below $k$ and $m=k^2-n\le C_0 k^{3/8}$. Every such packing has all four populations below, regardless of its orientation budget. The constants depend only on $C_0$.

| Absolute inclination | Required tiles | Where they occur in the four-orientation example |
| --- | --- | --- |
| At most $C_1 k^{-11/16}$ | $\Omega(k^2)$ | Upright grid |
| $\asymp k^{-5/8}$ | $\Omega(k^{13/8})$ | Long stacks |
| $\asymp k^{-1/4}$ | $\Omega(k^{9/8})$ | End columns |
| $\asymp k^{-1/8}$ | $\Omega(k^{3/4})$ | Wall blocks |

The intervals are disjoint. Even the best list of one, two or three inclinations therefore misses $\Omega(k^{13/8})$, $\Omega(k^{9/8})$ or $\Omega(k^{3/4})$ tiles, respectively. The construction attains all three orders at once.

[Lean proof of all four counts](../SquarePacking/WastedSpace/CompressionAngles/Populations.lean#L19) · [Matching construction](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33)

### The upper tail

For $E\le C L^{3/5}$ the following bound holds for every fractional part of $L$.

```math
T(x)\lesssim_C L^{6/5}x^{-3/2},
\qquad L^{-2/5}\le x\le\pi/4.
```

For each chosen $x$ in this range, a packing with at most five orientations attains the bound up to a constant factor even counting only tiles of inclination exactly $x$. Choosing $x$ to equal the original staircase tilt $\gamma\asymp L^{-1/5}$ gives $\Theta(L^{3/2})$ such tiles with at most four orientations.

### When a fourth inclination is necessary

At $x=L^{-1/5}$ the upper bound allows $T(x)$ of order $L^{3/2}$. With just three orientations away from integers, the [third orientation](#counts-with-two-or-three-orientations) contributes at most order $L^{7/5}$ tiles, and the other two inclinations are too small to contribute.

The reason involves another scale. If $T(x)$ reaches the upper order for sufficiently small $x$ in the stated range, at least order $L^{3/5}x^{-3/2}$ tiles must have inclination comparable to $\sqrt{x}$. At $x=L^{-1/5}$ this forces $\Omega(L^{9/10})$ tiles at scale $L^{-1/10}$, for every fractional part of $L$.

Away from integers, the new group, the two [required populations](#how-many-tiles-must-turn) and a nearly upright tile give **four distinct inclinations**. The same conclusion holds above a grid at $L=k+r$ with $0<r\le1/2$ and $N>k^2$ under the same waste bound.

### Sharp counts at several thresholds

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

With $m\ge3$ orientations, the **maximum number of distinct fixed exponents is $m-2$**. The unique maximizing set consists of the first $m-2$ terms of $2/5,1/5,1/10,\ldots$. Each successive halving reuses one scale and costs just one new orientation. [Theorem 12](../papers/tilt-scales-and-one-extra-square.pdf#page=22) · [Corollary 13](../papers/tilt-scales-and-one-extra-square.pdf#page=23) · [Lean formula](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L46)

[Tilt scales and one extra square](../papers/tilt-scales-and-one-extra-square.pdf) · [LaTeX](../papers/tilt-scales-and-one-extra-square.tex) · [Signed weight checks](../verification/external/orientations/README.md#signed-tile-margin)

### Prescribing the limiting counts

One family of packings can be sharp at **every rational exponent** in $(0,2/5]$ and have normalized counts tending to zero at every irrational exponent. More generally, the positive limits can occur on any at most countable set. The orientation cap can tend to infinity arbitrarily slowly.

For a family with $E\le C L^{3/5}$, write

```math
c_\beta=\liminf_{L\to\infty}\frac{T(L^{-\beta})}{L^{6/5+3\beta/2}},
\qquad 0<\beta\le 2/5.
```

The [square-root criterion](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L56) characterizes the possible profiles. A nonnegative profile occurs for some finite $C$ **if and only if**

```math
\boxed{K=\sum_{0<\beta\le 2/5}\sqrt{c_\beta}<\infty}.
```

The sum is the supremum over finite subsets. The construction gives ordinary limits at every exponent along all large real sides. If $K\le1/100$, the same limits are possible with exactly $k^2+1$ tiles at $L=k+Dk^{-2/5}$ for any fixed $D\ge2000$.

**Why square roots?** For any finite set of distinct exponents, the thresholds $y=L^{-\beta}$ eventually differ by factors of at least two. The [bound for separated thresholds](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L37) gives

```math
\sum_y y^{3/4}\sqrt{T(y)}\lesssim_C L^{3/5}.
```

Dividing by $L^{3/5}$ gives a sum of square roots of normalized counts. Taking lower limits bounds every finite sum by the same constant. Conversely, the [construction](../SquarePacking/WastedSpace/TailProfiles/Realize.lean#L39) allocates a rectangle to each of a growing finite list of exponents. The sum of square roots controls the total waste.

**An example.** Enumerate the rationals in $(0,2/5]$ as $b_1,b_2,\ldots$ without repetition. Choose $c_{b_j}=4^{-j}/10000$ for $j\ge1$ and zero elsewhere. The square roots sum to $1/100$, so the [rational example](../SquarePacking/WastedSpace/TailProfiles/Examples.lean#L18) works even with one extra tile.

**A common coefficient.** For $q$ prescribed exponents, assigning $(100q)^{-2}$ to each and zero elsewhere works with at most $3+2q$ orientations. For a sufficiently large fixed waste allowance, the best common lower coefficient has order **$q^{-2}$**. For the upper bound, a common coefficient $a$ contributes $q\sqrt a$ to the sum. The [bound on lower limits](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L42) keeps this sum bounded in terms of $C$ alone.

[Which tilt thresholds can be sharp together?](../papers/which-tilt-thresholds-can-be-sharp-together.pdf) · [LaTeX](../papers/which-tilt-thresholds-can-be-sharp-together.tex) · [Estimate for one band](../papers/which-tilt-thresholds-can-be-sharp-together.pdf#page=2) · [Summation and construction](../papers/which-tilt-thresholds-can-be-sharp-together.pdf#page=5)

## Open questions

- Does a fixed number of orientations suffice to attain the exact maximum tile count at every side length if the angles can be chosen anew for each side? This is one of [Evan Daniel’s questions on orientations](https://github.com/evand/square-packing/blob/main/lean/Sqpack/Conjectures.lean).
- In the [intervals where four orientations beat three](#when-four-orientations-beat-three), does $s^{(4)}(n)=s(n)$ always hold?
- At half-integer sides, how many tiles have inclination of order $L^{-1/5}$ in an exact maximizer? The [matching examples](#counts-with-two-or-three-orientations) allow a range of counts at the optimal order of waste.

## Verification

| Results | Proofs and checks |
| --- | --- |
| Waste and minimum side | **Lean** · [Two orientations](../SquarePacking/WastedSpace/TwoOrientationLower.lean#L110) · [Three or more](../SquarePacking/WastedSpace/Orientations.lean#L160) · [Exact optimality](../SquarePacking/WastedSpace/NonintegerOptima/Optimal.lean#L49) · [Fixed lists](../SquarePacking/WastedSpace/FixedOrientations/Improvement.lean#L55) |
| Shrinking and enlarging grids | **Lean** · [Three orientations](../SquarePacking/WastedSpace/CompressionAngles/Three.lean#L56) · [Four](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78) · [Extra tiles](../SquarePacking/WastedSpace/OrientationThreshold.lean) · [Finite starting grids](adding-squares.md#verification) also use external checks. |
| Tilt counts and limiting profiles | **Lean** · [Required scales](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L183) · [Sharp thresholds](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L57) · [Square-root criterion](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L56) |
| [Explicit cutoff for upright squares and diamonds](#upright-squares-and-diamonds) | **Partial Lean** · The [numerical deduction](../SquarePacking/Finite/Diamonds.lean#L88) assumes geometric estimates from the working manuscript. |

The [finite checks](../verification/external/orientations/README.md) test examples of staircase blocks, signed margins and compression constructions independently. No Lean theorem depends on those examples.

[Run the checks](verification.md#orientations-and-tilt) · [Lean library](lean.md) · [Unrestricted waste estimates](wasted-space.md)

<a id="waste-and-minimum-side"></a>

<details>
<summary>Waste and minimum side · Lean declarations</summary>

| Result | Lean proofs |
| --- | --- |
| Staircase construction | [Two layers](../SquarePacking/WastedSpace/Staircase/) · [Repeating blocks](../SquarePacking/WastedSpace/Staircase/Ends.lean) · [Assembling bands](../SquarePacking/WastedSpace/Staircase/Bands.lean) |
| Waste upper bounds | [$W^{(2)}(L)\le36L^{2/3}$](../SquarePacking/WastedSpace/Orientations.lean#L125) for $L\ge4000000^3$ and [$W^{(3)}(L)\le1800L^{3/5}$](../SquarePacking/WastedSpace/Orientations.lean#L135) for $L\ge2000^5$ |
| [Uniform additive gaps and one fixed tilt](adding-squares.md#verification) | [Prescribed counts](../SquarePacking/Finite/UniformGap.lean#L156) · [Common angle](../SquarePacking/Finite/Goebel/FixedTilt.lean#L55) · [Starting grids](../SquarePacking/Finite/GridCutoffs.lean#L88) |
| Upper bounds for prescribed counts | [Two orientations](../SquarePacking/Finite/Goebel/Upper.lean#L64) · [Above a grid](../SquarePacking/Finite/Goebel/Upper.lean#L70) · [Strict half-unit bound](../SquarePacking/Finite/Goebel/Upper.lean#L90) · [Three orientations](../SquarePacking/Finite/Goebel/Upper.lean#L162) |
| Waste away from integers | [One orientation](../SquarePacking/WastedSpace/Chords.lean#L105) · [Two orientations](../SquarePacking/WastedSpace/TwoOrientationLower.lean#L110) · [Three or more](../SquarePacking/WastedSpace/Orientations.lean#L160) |
| Lower bounds | [Signed chords](../SquarePacking/WastedSpace/Chords/Obstruction.lean#L119) · [Two freely chosen orientations](../SquarePacking/WastedSpace/TwoOrientationLower.lean#L86) · [Gap above zero](../SquarePacking/WastedSpace/FixedOrientations.lean#L74) |
| Fixed finite list | [Fixed fractional part](../SquarePacking/WastedSpace/FixedOrientations.lean#L146) · [Uniform bound above the grid count](../SquarePacking/WastedSpace/FixedOrientations/Improvement.lean#L26) · [Smaller packing with one free tilt](../SquarePacking/WastedSpace/FixedOrientations/Improvement.lean#L55) |
| Two orientations near integers | [Bounds above $k$](../SquarePacking/WastedSpace/TwoOrientationAbove.lean#L79) · [Bounds below $k$](../SquarePacking/WastedSpace/TwoOrientationBelow.lean#L63) · [Construction above](../SquarePacking/WastedSpace/TwoOrientations.lean#L22) · [Construction below](../SquarePacking/WastedSpace/TwoOrientations.lean#L94) |
| Deletions with two orientations | [Strict compression](../SquarePacking/WastedSpace/TwoOrientationBelow.lean#L100) · [Prescribed counts for $0\le m\le k$](../SquarePacking/WastedSpace/TwoOrientationBelow.lean#L138) |
| Noninteger optima | [Attainment](../SquarePacking/WastedSpace/NonintegerOptima/Sides.lean#L58) · [Exact criterion](../SquarePacking/WastedSpace/NonintegerOptima/Optimal.lean#L49) · [Three inclinations](../SquarePacking/WastedSpace/NonintegerOptima/Exceptions.lean#L110) · [Tiles outside any pair](../SquarePacking/WastedSpace/NonintegerOptima/Exceptions.lean#L70) |
| Improving a two-orientation packing | [Construction](../SquarePacking/WastedSpace/NonintegerOptima/Upper.lean#L106) · [Relative bound](../SquarePacking/WastedSpace/NonintegerOptima/Upper.lean#L129) · [Gain in count and side](../SquarePacking/WastedSpace/NonintegerOptima/Comparison.lean#L104) · [Side savings](../SquarePacking/WastedSpace/NonintegerOptima/Savings.lean#L63) · [Both signs allowed](../SquarePacking/WastedSpace/NonintegerOptima/Height.lean#L182) |

</details>

<a id="shrinking-and-enlarging-grids"></a>

<details>
<summary>Shrinking and enlarging grids · Lean declarations</summary>

| Result | Lean proofs |
| --- | --- |
| Three orientations | [Both bounds](../SquarePacking/WastedSpace/CompressionAngles/Three.lean#L56) · [Three inclinations](../SquarePacking/WastedSpace/CompressionAngles/Lower.lean#L96) · [$D^{(3)}(k)\le150 k^{2/5}$](../SquarePacking/WastedSpace/CompressionAngles/Three.lean#L20) for $k\ge10^{15}$ |
| Four orientations | [Both bounds](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78) · [$D^{(4)}(k)\le18000 k^{3/8}$](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33) for $k\ge10^{32}$ · [Unrestricted lower bound](../SquarePacking/Deficiency.lean#L23) |
| Counts under compression | [Four populations](../SquarePacking/WastedSpace/CompressionAngles/Populations.lean#L19) · [Tiles outside short lists](../SquarePacking/WastedSpace/CompressionAngles/Populations.lean#L82) · [Nested lists](../SquarePacking/WastedSpace/CompressionAngles/Lists.lean#L48) · [Matching construction](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33) |
| When three orientations force side $k$ | [Exact interval](../SquarePacking/WastedSpace/CompressionAngles/Interval.lean#L53) · [Exceptions](../SquarePacking/WastedSpace/CompressionAngles/Populations.lean#L146) · [Four inclinations in every optimum](../SquarePacking/WastedSpace/CompressionAngles/Interval.lean#L108) |
| Adding tiles | One orientation ([lower](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean#L128), [upper](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean#L145)) · Two ([lower](../SquarePacking/WastedSpace/OrientationThreshold.lean#L21), [upper](../SquarePacking/WastedSpace/OrientationThreshold.lean#L121)) · Three or more ([lower](../SquarePacking/WastedSpace/GridThreshold.lean#L46), [upper](../SquarePacking/WastedSpace/OrientationThreshold.lean#L159)) |
| [Explicit constructions](adding-squares.md#explicit-constructions) | [Upright borders](../SquarePacking/Finite/Goebel/Upper.lean#L176) · [Tilted rows](../SquarePacking/Finite/TiltedRows/Repeat.lean#L70) · [Initial grids and external checks](adding-squares.md#verification) |
| Beating the grid | [Grid interval for one orientation](../SquarePacking/WastedSpace/OrientationThreshold.lean#L60) · [Grid interval for two](../SquarePacking/WastedSpace/OrientationThreshold.lean#L69) · [Two small orientations](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean#L80) · [Largest inclination](../SquarePacking/WastedSpace/OrientationThreshold/Cap.lean#L23) |
| Signed weight | [Explicit margin](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L60) for $0<\varepsilon\le1/200$ and $\alpha\le1/100$ under the stated centre conditions. The [summed bounds](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L116) use the weak sign for the remaining placements with $\varepsilon,\alpha\le10^{-12}$. [Tile and packing estimates](adding-squares.md#the-explicit-tile-margin) |

</details>

<a id="tilt-counts-and-limiting-profiles"></a>

<details>
<summary>Tilt counts and limiting profiles · Lean declarations</summary>

| Result | Lean proofs |
| --- | --- |
| Nonupright tiles | [Largest inclination](../SquarePacking/WastedSpace/TiltScales.lean#L31) · [Total count](../SquarePacking/WastedSpace/TiltCounts.lean#L101), giving $p^3\lesssim E^2(p+T_+)$ for $T_+$ nonupright tiles and $`p=L\,\mathrm{dist}(L,\mathbb Z)`$ |
| Required populations | [Two disjoint intervals](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L183) · [Paper, §6](../papers/tilt-scales-and-one-extra-square.pdf#page=6) · [Two orientations](../SquarePacking/WastedSpace/TiltScales.lean#L189) · [Three orientations](../SquarePacking/WastedSpace/TiltScales/ThreeOrientations.lean#L76) |
| Above a grid | [Both counts](../SquarePacking/WastedSpace/TiltScales/Near.lean#L63) · For small $r$ and $kr^3$, [$\Omega(r^{-4})$ displaced tiles](../SquarePacking/WastedSpace/TiltScales/Obstruction.lean#L186) · [$\Omega(r^{-3/2})$ waste outside the slits](../SquarePacking/WastedSpace/TiltScales/OffSlit.lean#L94) · [One extra tile](../papers/tilt-scales-and-one-extra-square.pdf#page=15) |
| Matching examples | [Three-orientation range](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L189) · [Prescribed totals](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L173) · [Five orientations](../SquarePacking/WastedSpace/TiltScales/TailSharpness.lean#L92) · [Four at the larger tilt](../SquarePacking/WastedSpace/TiltScales/TailSharpness.lean#L110) · [Construction and counts](../papers/three-orientations-suffice-for-optimal-order-square-packing.pdf#page=11) |
| Upper tail | The [rectangle bound](../SquarePacking/WastedSpace/TiltCounts.lean#L168) gives $T(s^2)s^3\lesssim R^2$ for $R\ge\max(1,E)$, $s>0$ and $Rs^3\ge1$. Take $s=\sqrt{x}$ and $R=\max(1,C)L^{3/5}$. |
| Fourth inclination | [Scale $\sqrt{x}$](../SquarePacking/WastedSpace/TiltScales/Fourth.lean#L157) · [Count at $L^{-1/10}$](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L28) · [Away from integers](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L128) · [Above a grid](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L142) · [Fourth scale, p. 20](../papers/tilt-scales-and-one-extra-square.pdf#page=20) |
| Sharp counts at several thresholds | [Minimum away from integers](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L57) · [One extra tile](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L78) · [Unique maximizing set](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L95) |
| Prescribed limits | [Construction](../SquarePacking/WastedSpace/TailProfiles/Realize.lean) · [Countable supports](../SquarePacking/WastedSpace/TailProfiles/Supports.lean) · [Rational exponents](../SquarePacking/WastedSpace/TailProfiles/Examples.lean#L18) · [Common coefficient](../SquarePacking/WastedSpace/TailProfiles/Examples.lean#L45) |
| Necessity and equivalence | [Diagonal estimate](../SquarePacking/WastedSpace/TailProfiles/Diagonal.lean#L28) · [Separated tails](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L37) · [Lower limits](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L42) · [Full criterion](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L56) |

</details>

[Back to the comparison](#theorems) · [Square packing](square-packing.md) · [Why waste forces tilt](wasted-space.md#counting-tilted-tiles) · [Paper index](../papers/README.md)
