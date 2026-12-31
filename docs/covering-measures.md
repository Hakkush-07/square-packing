# Covering measures and fractional square packing

[All results](../README.md#results) · [Notation](notation.md#covering-measures) · [Grid deficiency](grid-deficiency.md) · [Orientations and tilt](orientations.md) · [Lean proofs](lean.md#covering-measures)

**How many orientations keep the best covering measure close to the area of the board?** No fixed finite list works for arbitrarily large boards. Through side $N$, the minimum number of nonzero orientations in one common list grows as $\Theta_C(\log\log N)$ for any sufficiently large fixed saving bound $C$. Integer sides alone force this growth. A nested family of lists works for every real side through $N$.

**Partial Lean.** The [lower bound on the list length](../SquarePacking/Covering/Obstruction.lean#L40) is proved in Lean. The matching bounds for [integer](../SquarePacking/Covering/Sparse.lean#L83) and [real sides](../SquarePacking/Covering/Sparse.lean#L91) use [weighted estimates](../SquarePacking/Covering/Sparse/Bounded.lean#L24) proved in the [paper](../papers/bounded-savings-for-square-covering-measures.pdf).

## The model

Here a measure assigns weight to each possible tile in a packing. For the geometric problem of placing unit squares so their union covers the board, see [square covering](square-covering.md).

On the **open board** $B_L=(0,L)^2$, test every **closed unit square** $Q\subset B_L$ whose orientation belongs to $\Theta$. A cover is a finite nonnegative Borel measure $\mu$ giving each test mass at least one. It can place mass on points or lines. Write

```math
\tau_\Theta(L)=\inf_{\mu\,\mathrm{covering}}\mu(B_L),
\qquad S_\Theta(L)=L^2-\tau_\Theta(L).
```

Area measure gives zero saving. Testing more orientations can only increase the minimum cost $\tau_\Theta$ and decrease the best saving $S_\Theta$. For the list bounds, include the upright orientation for free and count the $n$ distinct nonzero orientations modulo a quarter turn.

## Results

| Setting | Result | Proof and inputs |
| --- | --- | --- |
| [One list for sides through $N$](#how-many-angles-must-a-common-list-contain) | $m_C(N)=\Theta_C(\log\log N)$ for every fixed $C\ge C_0$. The [construction](#a-nested-list-of-tilts) uses both signs of at most 19 tilts per level. | [Lean lower bound](../SquarePacking/Covering/Obstruction.lean#L40) · [Partial Lean upper bound](verification.md#covering-measures) |
| [All tilts up to thirty degrees](#bounded-savings) | If $[-\pi/6,\pi/6]\subseteq\Theta$, then $0\le S_\Theta(L)\le C$ for every real $L>0$. The same constant bounds the saving on rectangles of aspect ratio at most two. | [Partial Lean](../SquarePacking/Covering/Bounded.lean#L93) · Weighted band estimates |
| [Restricted angles](#restricted-angles) | With $\lvert\sin\theta\rvert\le1/q$, the worst saving at offset $\alpha$ below an integer has order $q+\alpha q^2$ for $0\le\alpha\le1/2$. | [Lean lower bound](../SquarePacking/Covering/Restricted/Strips.lean#L214) · [Partial Lean upper bound](../SquarePacking/Covering/Restricted/Bounded.lean#L151) |
| [Mass near the walls](#where-the-line-mass-must-lie) | For the nested list, any fixed positive saving requires mass of order at least $k$ on the ends of the middle integer grid lines. | [Partial Lean](../SquarePacking/Covering/Sparse/Localization.lean#L113) · Line estimates |
| [Directional selectors](#directional-selectors) | Under fifth-order agreement with points outside weight $W$, the saving is at most $8W+O(k^{1/3})$. | [Partial Lean](../SquarePacking/Covering/Restricted/Selectors.lean#L151) · Restricted angles and [choice of exponent](verification.md#covering-measures) |
| [Excess in the interior](#how-the-rectangle-bound-works) | For a cover of mass at most the board area under the same tests, an axis-parallel interior rectangle at distance at least $r>0$ from each wall has excess mass at most $4CT/r$, where $T$ is the longer board side. | [Lean in terms of the worst saving](../SquarePacking/Covering/Rectangles.lean#L161) · The constant uses the rectangle bound |
| [A profile along one wall](#a-profile-along-one-wall) | At depth $H\ge22$, a fractional construction using upright rows and dyadic sines loses at most $44/H$ per unit length of wall. | [Lean for the row model](../SquarePacking/Covering/Wall.lean#L245) · [Manuscript, §8](../papers/bounded-savings-for-square-covering-measures.pdf) for the tiles |
| [Upright tests alone](#when-upright-tests-suffice) | At side $L>0$ the minimum mass is $(\lceil L\rceil-1)^2$. Zero extra angles suffice through integer side $N$ exactly when $C\ge2N-1$. | [Lean](../SquarePacking/Covering/Upright.lean#L40) · [Cutoff](../SquarePacking/Covering/Sparse.lean#L100) |
| [Any list of $n$ nonzero tilts](#why-fewer-angles-fail) | For any integer $d\ge1$, some $2d\le k\le 2d(33d^2)^{2^n-1}$ has $S_\Theta(k)>d$. | [Lean](../SquarePacking/Covering/Obstruction.lean#L31) |
| [One fixed list](#choosing-the-line-spacing) | $S_\Theta(k)\gtrsim_\Theta k^{1/(n+1)}$ along arbitrarily large integer sides. | [Lean](../SquarePacking/Covering/Obstruction.lean#L103) |
| [A common cosine denominator $m$](#a-cover-made-of-lines) | If $m\cos\theta$ is an integer for every listed tilt in $[-\pi/4,\pi/4)$, then $S_\Theta(k)\ge k/m$ for every integer $k\ge1$. | [Lean](../SquarePacking/Covering/Certificate.lean#L59) |
| [Fractional packing](#the-dual-packing) | For any orientation set, even an infinite one, the supremum of finite fractional packing weights equals the minimum cover cost. | [Lean](../SquarePacking/Covering/Duality.lean#L102) |
| [Ordinary packing](#strict-compression) | Every ordinary packing at a strictly smaller side using the tested orientations has at most $\tau_\Theta(L)$ tiles. In particular $S_{\mathrm{all}}(k)\le D(k)$. | [Lean](../SquarePacking/Covering/Transfer.lean#L52) |

## Bounded savings

Let $B=(0,X)\times(0,Y)$ with $1/2\le X/Y\le2$. Give mass at least one to every closed unit square in $B$ with tilt between $-30^\circ$ and $30^\circ$. For an absolute constant $C$, every such measure satisfies

```math
\mu(B)\ge XY-C.
```

The same bound holds if we also test squares touching the walls. Restrict the cover to the open board and all interior tests still pass. Subdividing a longer rectangle of sides $\ell\ge h>0$ into at most $\ell/h$ rectangles of aspect ratio at most two bounds its saving by $C\ell/h$.

**What this means for packing.** By [duality](#the-dual-packing), for every $\varepsilon>0$ there is a finite fractional packing with weight greater than $XY-C-\varepsilon$. For ordinary packings, the [first deletion count allowing strict compression](grid-deficiency.md) grows as $D(k)=\Theta(k^{3/8})$. Consequently

```math
0\le\frac{S_{\mathrm{all}}(k)}{D(k)}\le\frac{C}{D(k)}\longrightarrow0.
```

A cover can certify a lower bound on $D(k)$ by its saving alone. Even the best such certificate captures a [vanishing fraction of the required deletions](../SquarePacking/Covering/Comparison.lean#L21). The proof leaves $C$ unevaluated, so individual small deletion counts remain possible targets for certificates.

[Working paper](../papers/bounded-savings-for-square-covering-measures.pdf) · [LaTeX](../papers/bounded-savings-for-square-covering-measures.tex) · [Verification status](verification.md#covering-measures)

### How the rectangle bound works

Fix $N$ and let $M_N$ be the supremum of the savings on rectangles of aspect ratio at most two with sides at most $N$. Start with $M_N\le N^2$. Consider such a board of longer side $T$ and a cover of mass at most its area.

1. **Use the complement.** Surround an axis-parallel rectangle $I$ at distance at least $r>0$ from the walls with four disjoint open rectangles. Extend each one past a different corner of $I$ so that every side is at least $r$. Each uses at most $T/r$ pieces of aspect ratio at most two. The mass required outside $I$ gives $\mu(I)-\mathrm{area}(I)\le4(T/r)M_N$, even when $I$ is a line or a point.
2. **Cut the board from opposite ends.** On each axis take two intervals of integer lengths covering that side with overlap less than one. Counting the four corner grids and averaging the cuts reduces the saving to excess mass on arcs modulo one. At integer sides the overlaps are lines, so atoms matter.
3. **Average tilted tests.** Group the mass into bands according to distance from the walls. A tilted chord compares two moving averages on the circle. Using both signs of the tilt cancels the first derivative across the band. Estimating the remaining derivative separately bounds the discrepancy of a band at depth $r$ by a constant times $(1+M_N)r^{-1/9}$.
4. **Sum over depths.** Above a fixed cutoff, take successive depths in ratio $512$. The errors form a geometric series. Choose the cutoff large enough that their sum is at most $(1+M_N)/2$. The strips left near the walls cost an absolute constant $C_1$. Thus $M_N\le C_1+(1+M_N)/2$, uniformly in $N$.

Substituting the uniform bound back into the first step gives the interior estimate in the table. For smooth weights the integrated excess of upright tests in a band, divided by the length of the wall, is $O(1/r)$ under the support conditions in Section 8 of the paper.

### A profile along one wall

There is also a direct construction on a half-plane. Spread tile centers uniformly parallel to the wall. A tilted row of mass $\cos\theta$ per unit wall length advances a uniform interval of width $\lvert\sin\theta\rvert$ by $\cos\theta$. Its load is the difference between the distribution functions before and after that advance.

Start with width $2^{-m}$ just above the wall. At each stage use upright rows on one path and tilted rows on the other. Choose the number of rows greedily so the shorter path ends almost one interval behind the longer one. A small delay makes the intervals adjacent. Their equal mixture doubles the width. Once the width reaches one, continue with ordinary area measure on upright centers. The loads telescope and never exceed one.

For $22\cdot2^m\le H$ the mass on center heights up to $H$ is at least $H-2^{-m}$ per unit length. Taking the largest such $m$ gives the loss bound $44/H$. This constant belongs to the wall construction. The rectangle theorem uses a separate argument.

[Row identity and schedule](../SquarePacking/Covering/Wall.lean) · [Arithmetic checks](../verification/external/covering/README.md#wall-schedules-and-bands)

## Restricted angles

Allow every tilt with $\lvert\sin\theta\rvert\le1/q$, including zero, and write $S_{1/q}$ for the best saving. Larger $q$ means a narrower range of angles. Fix the distance $\alpha$ below an integer, and vary the integer $k$. For $q\ge16$ and $0\le\alpha\le1/2$,

```math
\frac{q+\alpha q^2}{64}
\le \sup_{k\in\mathbb N, k\ge1} S_{1/q}(k-\alpha)
\le C(q+\alpha q^2).
```

The upper bound holds for every $k$. The constructions choose $k$ depending on $q$ and $\alpha$. The worst saving grows linearly in $q$ on integer boards and quadratically on half-integer boards. The two terms balance at $\alpha=1/q$.

For any $L>0$ and $q\ge2$, put $\alpha=\lceil L\rceil-L$ and $\beta=L-\lfloor L\rfloor$. The bounds from the two neighboring integers give

```math
S_{1/q}(L)\le C\big(q+\min(\alpha q^2,\beta L)\big).
```

The proof first bounds the saving on comparable rectangles by $O(q^2)$. It then uses two opposite [wall profiles](#a-profile-along-one-wall) to estimate the excess mass on a short arc. The term proportional to the arc length cancels against the area counted twice by the cuts.

### Lines and thin strips

For $\alpha\le1/q$, take $k=\lfloor q/2\rfloor$. The [vertical integer lines](../SquarePacking/Covering/Certificate.lean#L174) with length density $1/(1-1/q)$ save at least $q/8$ on the integer board. Restricting this cover to side $k-\alpha$ costs at most one unit of saving.

For $1/q\le\alpha\le1/2$, take $k=\lfloor\alpha q^2/4\rfloor$. Use area density $1/(\alpha-q^{-2})$ on the vertical strips $j-\alpha\le x\le j$ for integers $1\le j<k$. Each unit segment parallel to the tile's first axis projects onto an interval of length $\cos\theta$. It misses at most $1-\cos\theta\le q^{-2}$ of a full period. Integrating along the other tile coordinate proves coverage. The strips save at least $(k-\alpha)/4$.

**Why the board size matters.** When $L\ge q^2$, the bound implies $S_{1/q}(L)\lesssim q+L\mathrm{dist}(L,\mathbb Z)$. This fails uniformly for smaller boards. Take $q=t^2$, $\alpha=1/t$ and $L=\lfloor t^3/4\rfloor-1/t$ with $t\ge4$. The strips save at least $t^3/32$, while $q+\alpha L\le5t^2/4$.

[Theorem 12 and strip diagram](../papers/bounded-savings-for-square-covering-measures.pdf#page=16) · [Lower bound](../SquarePacking/Covering/Restricted/Strips.lean#L214) · [Counterexample](../SquarePacking/Covering/Restricted/Strips.lean#L231) · [Upper bound with weighted estimates](../SquarePacking/Covering/Restricted/Bounded.lean#L151)

## How many angles must a common list contain?

Let $m_C(N)$ be the least number of nonzero orientations in a single list with $S_\Theta(k)\le C$ at every integer $1\le k\le N$. Write $m_C^{\mathrm{real}}(N)$ when the same list must work at every real side $0<L\le N$. Set either minimum to infinity if no qualifying list exists.

There is an absolute $C_0\ge1$ such that for $C\ge C_0$, $d=\lceil C\rceil$ and integers $N\ge2$,

```math
\begin{aligned}
\frac{\log\log N-\log\log(33d^2)}{\log 2}
&<m_C(N)\le m_C^{\mathrm{real}}(N)\\
&\le 38\big(1+\log_{17/16}(\log_2 N)\big).
\end{aligned}
```

Thus **both minima have order $\log\log N$**. The construction works on every rectangle of aspect ratio at most two with both sides at most $N$. By [duality](#the-dual-packing), the same list permits finite fractional packings of weight greater than $XY-C_0-\varepsilon$ for each such rectangle and every $\varepsilon>0$.

The list may depend on $N$. Choosing a separate list for each individual board is a different question. The [angle count for ordinary packings](orientations.md#part-i-how-many-orientations-are-necessary) also has different constraints.

[Theorem 9 and proof](../papers/bounded-savings-for-square-covering-measures.pdf#page=10) · [Lean statements](../SquarePacking/Covering/Sparse.lean#L83) · [Verification status](verification.md#covering-measures)

### When upright tests suffice

Take $n<L\le n+1$ with $n$ a nonnegative integer. Place one unit of mass at each of the $n^2$ interior integer lattice points. Every closed upright test contains at least one such point. Conversely, $n^2$ disjoint closed unit tiles fit with small gaps. These two bounds give the [exact minimum mass](../SquarePacking/Covering/Upright.lean#L40) $n^2$.

The saving $L^2-n^2$ reaches its largest value through side $N$ at $L=N$. Thus for both integer and real sides, [the upright orientation suffices](../SquarePacking/Covering/Sparse.lean#L100) exactly when $C\ge2N-1$.

### A nested list of tilts

Start with $n_0=1$ and set $n_{j+1}=\lfloor17n_j/16\rfloor+1$. Keep the levels with $16\le 2^{n_j}\le N$. At each level put $u=2^{-n_j}$ and $B=\lceil u^{-1/16}\rceil$. Include the upright orientation and both signs of the tilts with sine magnitudes

```math
u,\qquad u+\frac{u}{B^\ell}\quad(1\le\ell\le16),
\qquad \frac{\sqrt u}{4},\qquad \frac{\sqrt u}{4}+\frac{u}{4}.
```

Increasing $N$ preserves every earlier entry. Each level contributes at most 38 nonzero orientations within $30^\circ$ of upright. Since $n_j\ge(17/16)^j$, the number of levels is at most $1+\log_{17/16}(\log_2 N)$.

At $N=16$, the last two magnitudes equal $u$ and $u+u/B^2$. Removing these repetitions leaves 34 nonzero tilts. The [list generator](../verification/external/covering/README.md#common-lists) prints the exact entries. This construction aims for the correct growth rate. For example, with $C=31$ the upright orientation alone already works through side 16. The proof leaves the general threshold $C_0$ unevaluated.

<details>
<summary>How nineteen magnitudes control a whole band</summary>

The [cut argument](#how-the-rectangle-bound-works) compares averages of a periodic function. Repeating a step of fixed length uses the same averaging window. The first seventeen magnitudes let us choose the displacement one base-$B$ digit at a time. After sixteen digits the remaining error is at most $u/B^{16}\le u^2$. This controls the function on two intervals of length $u$.

The last two magnitudes connect the intervals. Each length uses one averaging window. At the point where the lengths change, averaging in either order gives the same value, even for a measure with atoms.

For a band of depth $r=p^{94}$ use the first levels with $2^{n_j}\ge p^{32}$ and $2^{n_j}\ge p^{48}$. The first controls the derivative term. The second bounds the discrepancy by a constant times $(1+M_N)r^{-1/47}$. These errors are summable, so the same rectangle argument gives a uniform bound.

[Digit steps](../SquarePacking/Covering/Sparse/Mesh.lean#L67) · [Connecting two intervals](../SquarePacking/Covering/Sparse/Crossing.lean#L100) · [Discrete circle estimate](../SquarePacking/Covering/Sparse/Discrepancy.lean#L42)

</details>

### Where the line mass must lie

Test the [nested list](#a-nested-list-of-tilts) through $N\ge k$ on an integer board of side $k$. This also applies to a cover testing all orientations. Consider the parts of the middle grid lines near the transverse walls. On vertical integer lines with $k/4\le x\le3k/4$, take the points within $2R$ of the top or bottom. On horizontal integer lines in the middle half, take the points within $2R$ of the left or right wall. Call the union $A_R$.

For sufficiently large $R$, $k\ge8R$ and $\mu(B_k)\le k^2$,

```math
k^2-\mu(B_k)\lesssim R^{-1/47}+\frac{\mu(A_R)}{k}.
```

Thus any fixed saving $d>0$ requires at least $c_d k$ mass on these portions of the lines for some fixed wall depth. Mass confined to bounded corner patches cannot do this. The proof stops the partition at depth comparable to $R$ and counts the atoms on the cuts exactly.

[Theorem 11](../papers/bounded-savings-for-square-covering-measures.pdf#page=15) · [Localization](../SquarePacking/Covering/Sparse/Localization.lean#L70) · [Fixed savings](../SquarePacking/Covering/Sparse/Localization.lean#L113)

### Why fewer angles fail

For any $C\ge0$ take $d=\max(1,\lceil C\rceil)$. The [line construction](#choosing-the-line-spacing) shows that a list with $n$ nonzero orientations working through $N$ must satisfy

```math
N<2d(33d^2)^{2^n-1}\le (33d^2)^{2^n}.
```

Taking logarithms twice gives, for $N>1$,

```math
m_C(N)>\frac{\log\log N-\log\log(33d^2)}{\log 2}.
```

[Finite bound](../SquarePacking/Covering/Obstruction.lean#L31) · [Logarithmic bound](../SquarePacking/Covering/Obstruction.lean#L40)

## A cover made of lines

Take the $km-1$ vertical lines $x=j/m$ strictly inside an integer board of side $k$. Give each line density $1/m$. The total mass is $k^2-k/m$. Every upright test meets at least $m$ complete unit chords, counting any edge on a line.

![A side-three board with fourteen vertical lines. An upright square meets five equal chords and a tilted square meets seven unequal chords. Both totals are five.](assets/covering-lines.svg)

*The plots show vertical chord length against horizontal position. At spacing $1/5$ the marked lengths sum to five for each tile, so each receives mass one.*

For a tilted test at angle $\theta$, put $s=\lvert\sin\theta\rvert$ and $c=\cos\theta$ with $0<s\le c$. Its mass $M$ satisfies

```math
\lvert M-1\rvert\le
\frac{\lVert mc\rVert}{m^2cs}\le\frac{s}{m},
```

where $\lVert u\rVert$ is distance to the nearest integer. Thus a common cosine denominator makes the tilted masses exactly one. For example, upright squares and squares with cosine $4/5$ admit a saving of at least $k/5$ at every integer side.

<details>
<summary>Why the estimate holds at every center</summary>

At horizontal center $x$, let $a=mc$, $b=ms$ and $t=m(x+(c+s)/2)$. The chord on line $j$ has length $T(t-j)/(mcs)$, where $T(u)$ is the length of $[0,a]\cap[u-b,u]$. Writing $u_+=\max(u,0)$ gives

```math
T(u)=u_+-(u-a)_+-(u-b)_++(u-a-b)_+.
```

For $0\le v\le km$ the sum of $\max(v-j,0)$ over the interior lines equals $v(v-1)/2+R(v)$, where $R(v)=\lbrace v\rbrace(1-\lbrace v\rbrace)/2$ and braces denote fractional part. All four arguments lie in this range because the tile fits. The quadratic terms contribute $ab$. The remainder is

```math
R(t)-R(t-a)-R(t-b)+R(t-a-b).
```

The function $R$ is periodic of period one and $1/2$-Lipschitz. Each pair contributes at most $\lVert a\rVert/2$ in absolute value. Dividing by $ab$ gives the first inequality. The second follows from $\lVert mc\rVert\le m(1-c)$ and $c(1+c)\ge1$.

[Chord geometry](../SquarePacking/Covering/Sections.lean) · [Finite sum](../SquarePacking/Covering/Tent.lean) · [Pointwise estimate](../SquarePacking/Covering/Certificate.lean#L90)

</details>

### Choosing the line spacing

Fix $d\ge1$ integral and set $k=2dm$. It suffices that every tilt satisfies either

```math
\lVert mc\rVert\le\frac{s}{8d}
\quad\text{or}\quad
s\le\frac{1}{4dm}.
```

The first test uses $c\ge1/2$ and the second uses the small-tilt estimate. Each tile receives at least $1-\eta$ with $\eta=1/(4dm^2)$. Dividing the line densities by $1-\eta$ gives a cover saving

```math
k^2-\frac{k^2-k/m}{1-\eta}=\frac{d}{1-\eta}>d.
```

**Example.** For upright squares and diamonds, take $d=10$ and $m=41$. The first test holds because $\lvert41-29\sqrt2\rvert=1/(41+29\sqrt2)<1/80$. At $k=820$ the saving is at least $672400/67239>10$. Consequently a packing using those two orientations needs at least **eleven deletions** to fit strictly below side $820$.

To find $m$ for several tilts, order their sines by decreasing magnitude and put $Q_0=1$ and $Q_j=\prod_{i=1}^j\lceil8d/s_i\rceil$. In coordinate $i$, divide the unit interval into $\lceil8d/s_i\rceil$ equal parts. Among the $Q_j+1$ vectors of fractional parts of $t(c_1,\ldots,c_j)$ for $0\le t\le Q_j$, two occupy the same box. The difference of their indices gives $1\le m\le Q_j$ satisfying the first test in all $j$ coordinates.

Stop when all tilts are included or $s_{j+1}\le1/(4dQ_j)$. The remaining tilts pass the second test. Each step before stopping has $Q_{j+1}\le33d^2Q_j^2$, giving the uniform bound in the table. For a fixed list we can use all $n$ coordinates immediately. Then $Q_n\le d^n\prod_i\lceil8/s_i\rceil$, so $2d\le k\lesssim_\Theta d^{n+1}$. Letting $d$ grow gives the fixed-list result.

[Line certificate](../SquarePacking/Covering/Certificate.lean#L135) · [Simultaneous approximation](../SquarePacking/Covering/Approximation.lean) · [Fixed list](../SquarePacking/Covering/Obstruction.lean#L103) · [Exact examples](../verification/external/covering/README.md)

## The dual packing

A finite fractional packing gives legal tiles $Q_i$ weights $a_i\ge0$ with $\sum_{i:x\in Q_i}a_i\le1$ at every point, **including shared boundaries**. Then

```math
\sup\sum_i a_i=\tau_\Theta(L)=\min_{\mu\,\mathrm{covering}}\mu(B_L).
```

Integrating the pointwise constraint against a cover bounds every packing weight by the cover cost. Conversely, for a finite family of tests each point gives a zero-one vector recording which tiles contain it. Finite-dimensional separation gives a covering measure at the fractional budget. Otherwise the separating functional would give a heavier fractional packing.

Measures of bounded mass supported on $[0,L]^2$ form a weakly compact family. Each constraint $\mu(Q)\ge1$ is closed because $Q$ is closed. The finite intersection property gives one measure for all tests. Restricting it to $B_L$ preserves every constraint. Thus the cover attains its minimum, and finite fractional packings come within any $\varepsilon>0$ of it.

### Strict compression

Suppose an ordinary packing fits at side $0<x<L$. Multiply all center coordinates by $L/x$, keeping the tiles at unit size. Each resulting closed tile lies inside the interior of its dilated original, so these closed tiles are pairwise disjoint and strictly inside $B_L$. Assigning them weight one gives a fractional packing. This is why a saving bounds the deletions required under the same orientation restriction.

For unrestricted angles this gives $S_{\mathrm{all}}(k)\le D(k)$. A certificate for a short list applies only to packings using that list. The [closed-board questions](related-problems.md#covering-measures) also test tiles touching the walls.

### Directional selectors

A [directional selector](https://github.com/jlevy/squares/issues/1447) prescribes a scalar $f(u)$ in each unit direction $u$. A tile claims it if every scalar belongs to the tile’s corresponding projection. A point $p$ gives the special case $f(u)=p\cdot u$.

On the integer board $B_k$, suppose each tile claims weight at least one from a system of total weight $T$. Outside an exceptional set of weight $W$, assume each selector has a single point $p$ with $\lvert f(u)-p\cdot u\rvert\le\delta$ for both unit normals of every orientation with $\lvert\sin\theta\rvert\le1/q$, where $q\ge2$. With measurable claims and exceptional set, [fractional duality](#the-dual-packing) gives

```math
\tau_{1/q}\!\left(\frac{k}{1+2\delta}\right)
\le T+\big(4(1+1/q)^2-1\big)W.
```

The [restricted-angle bound](#restricted-angles) therefore yields $k^2-T\le8W+O(q+\delta k^2+\delta kq^2)$. The last term is at most $\delta k^2$ when $q^2\le k$.

Suppose the error is at most $M\lvert\sin\theta\rvert^b$ in a fixed neighborhood of zero, uniformly across boards, with $b\ge3$. Taking $q=k^{2/(b+1)}$ gives $k^2-T\le8W+O_M(k^{2/(b+1)})$. Fifth-order agreement gives an error of order $k^{1/3}$. For $b>13/3$, saving a fixed positive multiple of $k^{3/8}$ requires $W=\Omega(k^{3/8})$.

This condition concerns the behavior of a family of selectors as $k$ grows. It imposes no such agreement assumption on the [finite certificates](finite-square-packing.md#eight-deletions-from-a-square-grid).

[Proposition 13](../papers/bounded-savings-for-square-covering-measures.pdf#page=22) · [Reduction in Lean](../SquarePacking/Covering/Restricted/Selectors.lean#L98) · [Power bound](../SquarePacking/Covering/Restricted/Selectors.lean#L151)

## Verification

Lean proves fractional duality, strict compression, the exact upright case, the line certificates and the lower bound on list length. It also verifies the one-dimensional wall model, the nested lists, their size, both circle estimates and the summation of the band errors.

The [strip examples](../SquarePacking/Covering/Restricted/Strips.lean) and the [selector reduction](../SquarePacking/Covering/Restricted/Selectors.lean#L98) are fully proved in Lean. The uniform upper bounds and boundary localization have **partial Lean proofs**. The [paper](../papers/bounded-savings-for-square-covering-measures.pdf) proves the weighted estimates for [an interval of tilts](../SquarePacking/Covering/Bounded.lean#L31) and [a finite set of tilts](../SquarePacking/Covering/Sparse/Bounded.lean#L24), and realizes the wall profile by tiles. Lean derives the matching order of the minimum list size from the finite-set estimates. The [verification guide](verification.md#covering-measures) lists the additional inputs for small angles and line mass. The [exact checks](../verification/external/covering/README.md) test examples of the constructions and identities.

[Definitions](../SquarePacking/Covering/Basic.lean) · [Finite separation](../SquarePacking/Covering/Separation.lean) · [Duality](../SquarePacking/Covering/Duality.lean#L102) · [Ordinary packings](../SquarePacking/Covering/Transfer.lean#L52) · [Build and check](verification.md#covering-measures)

Related work includes [line and area certificates](https://github.com/jlevy/squares/issues/1424), [asa.jp’s nine-deletion proof](https://github.com/asa20261224/squares-k2-minus-9/blob/main/PROOF.md) and the [Squares Project discussion of fractional duality](https://github.com/jlevy/squares/blob/main/docs/project/research/research-2026-09-10-x027-fractional-duality.md). Check the board and boundary conventions when comparing formulations.
