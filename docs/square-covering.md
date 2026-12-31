# Covering a square with unit squares

[All results](../README.md#results) · [Notation](notation.md#square-covering) · [Main results](#main-results) · [Proof idea](#proof-idea) · [Papers](../papers/README.md#square-covering) · [Lean proofs](lean.md#square-covering)

**How many more tiles does it take to cover a square just beyond side $k$?** At side $k$, a grid of $k^2$ tiles is exact. The fewest extra tiles that allow any strict enlargement are [asymptotic to $(20/3^{3/5})k^{3/5}$](#why-a-tiny-increase-matters). Three orientations suffice for the same order of growth. Approaching the next integer from below, the excess passes through [three ranges](#approaching-an-integer-from-below) and falls to zero.

![A square splits into an upright grid and two bands. Each band has two orange end pieces. Six tilted stacks cover the middle of the enlarged band, and hatching marks the parts beyond its edges.](assets/covering-bands.svg)

*The tilted stacks reach both edges of a band. The hatched pieces count toward the excess. Each orange trapezoid needs its own cover.* [How the bands work](#how-the-bands-work)

## Main results

A cover must reach every point of the closed target. Unit squares can rotate independently, overlap and cross the walls. Write $N(L)$ for the fewest tiles covering side $L$, $C(L)=N(L)-L^2$ for the excess and $S(n)$ for the [greatest side covered](../SquarePacking/SquareCovering/Attainment.lean#L80) by $n\ge1$ tiles. A superscript $(3)$ allows at most three orientations modulo a quarter turn, chosen afresh for each target. [Covering measures](covering-measures.md) are a separate tool for proving packing bounds.

Let $\Delta=\lceil L\rceil-L$, $K=20/3^{3/5}$ and $\Pi(k)=\min_{\epsilon>0}N(k+\epsilon)$. The three-orientation version uses the same minimum with the angle restriction. For comparison, $s(n)$ is the [least side that packs $n$ tiles](adding-squares.md).

[Covering a square with unit squares](../papers/covering-a-square-with-unit-squares.pdf) proves the order bounds and the three-orientation result. [The leading cost of covering a square](../papers/the-leading-cost-of-covering-a-square.pdf) gives the coefficient, the comparison with packing and the inverse formulas.

| Question | Result | Verification |
| --- | --- | --- |
| What is the excess at any large real side? | The [three ranges](#approaching-an-integer-from-below) meet at $\Delta=L^{-5/8}$ and $\Delta=L^{-3/7}$. | [Lean](../SquarePacking/SquareCovering/Profile/Order.lean) |
| What is the sharp coefficient for unrestricted covers? | [The relative limit](#sharp-coefficient) is $20/3^{3/5}$ on the scale $L^{3/5}\Delta^{2/5}$ when $\Delta L^{3/7}\to\infty$. The additive formula holds across all real sides. | [Lean](../SquarePacking/SquareCovering/Sharp/Limits.lean) |
| [How does excess compare with packing waste?](#covering-excess-and-packing-waste) | For each fixed $0<r<1$, $C(k+r)\sim W(k+r)$. At $r=1/2$ the common coefficient is $10(2/3)^{3/5}$. For [moving fractions](#covering-excess-and-packing-waste), the grid can give a smaller packing cost. | [Lean](../SquarePacking/SquareCovering/SharpComparison.lean) |
| [What does strict enlargement cost?](#why-a-tiny-increase-matters) | $\Pi(k)-k^2\sim Kk^{3/5}\sim s(k^2+1)^2-k^2$. With three orientations, $\Pi^{(3)}(k)-k^2\asymp k^{3/5}$. | [Lean comparison](../SquarePacking/SquareCovering/GridThresholds.lean) · [Three orientations](../SquarePacking/SquareCovering/Order.lean) |
| [How large a square can $n$ tiles cover?](#largest-side-for-a-fixed-count) | The formula for $\sqrt n-S(n)$ takes the smaller of the grid shortfall and the correction from the sharp covering law. | [Lean additive](../SquarePacking/SquareCovering/Inverse/Additive.lean) · [Relative](../SquarePacking/SquareCovering/Inverse/Relative.lean) |
| [What if we remove $m$ tiles from $k^2$?](#below-a-square-count) | Matching orders for the unused tile area when $k^{3/8}\le m\le k$, and bounds on the side for smaller $m$. | [Lean](../SquarePacking/SquareCovering/Inverse/Deletions.lean) |
| How many tiles can we add without increasing the maximum side? | [$S(n)=k$ exactly when $k^2\le n<\Pi(k)$](#why-a-tiny-increase-matters). This includes $n=k^2+m$ for all large $k$ when $0\le m=o(k^{3/5})$, also with three orientations. | [Exact interval](../SquarePacking/SquareCovering/Enlargement.lean#L153) · [Lean limit](../SquarePacking/SquareCovering/Order.lean) |
| Do three orientations suffice for the same order at half-integers? | $C(k+1/2)\asymp C^{(3)}(k+1/2)\asymp k^{3/5}$. | [Lean](../SquarePacking/SquareCovering/Order.lean) |
| [How much excess is sufficient with three orientations?](#how-the-bands-work) | $C(L)\le C^{(3)}(L)\le614400 L^{3/5}$ for every $L\ge1$. | [Lean](../SquarePacking/SquareCovering/Construction/UpperBound.lean) |
| When is this the right order? | $C(L)\asymp C^{(3)}(L)\asymp L^{3/5}$ for $\Delta\ge\delta>0$ with $\delta$ fixed. | [Lean lower bound](../SquarePacking/SquareCovering/Rigidity/TransportBound.lean) |
| How much tilt must an optimal cover have? | On [most rows and columns](#tilt-on-straight-sections), the integral of squared tilt is at least $(2-o(1))\Delta$ when $\Delta L^{5/8}\to\infty$. | [Lean](../SquarePacking/SquareCovering/Sharp/Straight.lean) |
| How much variation can both directions use? | Under the [window hypotheses](#one-excess-budget-for-both-directions), the six costs together are at most $(2+3\epsilon)C(L)$ for suitable parameters. | [Lean, conditional on the profiles and variation measures](../SquarePacking/SquareCovering/Sharp/SixCosts.lean) |

## Approaching an integer from below

The [uniform covering theorem](../SquarePacking/SquareCovering/Profile/Order.lean) gives the following orders for unrestricted covers. The constants are independent of how $\Delta$ varies with $L$.

| Distance to the next integer | Order of $C(L)$ |
| --- | --- |
| $0<\Delta\le L^{-5/8}$ | $L\Delta$ |
| $L^{-5/8}\le\Delta\le L^{-3/7}$ | $L^{6/11}\Delta^{3/11}$ |
| $L^{-3/7}\le\Delta<1$ | $L^{3/5}\Delta^{2/5}$ |

The adjacent formulas agree at both endpoints. They give $L^{3/8}$ at the first transition and $L^{3/7}$ at the second. At a positive integer $k$, the grid gives $N(k)=k^2$ and $C(k)=0$ exactly.

In the first range the grid of side $k=\lceil L\rceil$ has excess $k^2-L^2=(k+L)\Delta$. The lower bound shows that this is optimal up to a constant factor. The [bounds for one saved tile](#below-a-square-count) leave a gap for the side reduction $k-S(k^2-1)$.

The lower estimates apply to any positive orientation budget. The construction for the full profile can use a growing number of orientations. The [three-orientation estimate](#how-the-bands-work) already gives the right order for $\Delta\ge L^{-1/4}$. Indeed $L^{3/5}\Delta^{2/5}\ge\sqrt L$ there, so the extra term in that estimate is harmless. This comparison gives the order only. The sharp coefficient below concerns unrestricted covers.

[Profile paper, Theorems 1 and 2](../papers/covering-a-square-with-unit-squares.pdf#page=1) · [LaTeX](../papers/covering-a-square-with-unit-squares.tex)

## Sharp coefficient

Put $K=20/3^{3/5}$. For unrestricted covers the [upper and lower bounds match](../SquarePacking/SquareCovering/Sharp/Limits.lean). If $L\to\infty$ and $\Delta L^{3/7}\to\infty$, then

```math
\frac{C(L)}{L^{3/5}\Delta^{2/5}}\longrightarrow K.
```

This condition allows $L$ to approach an integer from below, provided the gap shrinks more slowly than $L^{-3/7}$.

There is a second formula, uniform over **all real sides** as $L\to\infty$,

```math
C(L)=K L^{3/5}\Delta^{2/5}+o(L^{3/5}).
```

At integer sides both $C(L)$ and the leading term vanish. When $\Delta$ is small, the additive error can be larger than the leading term. The [three ranges](#approaching-an-integer-from-below) give the order of the excess there.

The [lower bound](../SquarePacking/SquareCovering/Sharp/ProfileLower.lean) already gives $C(L)\ge (K-\epsilon)L^{3/5}\Delta^{2/5}$ for every $\epsilon>0$ and all sufficiently large $L$ with $\Delta L^{3/7}\ge1$. The [construction](../SquarePacking/SquareCovering/Sharp/Upper.lean) gives the explicit inequality

```math
C(L)\le K L^{3/5}\Delta^{2/5}+10^{13}L^{11/20}
\qquad (L\ge1).
```

The relative limit uses a [finer construction estimate](../SquarePacking/SquareCovering/Sharp/Errors.lean) when the gap shrinks. The lower bound at the transition alone gives no matching upper coefficient there.

[Sharp paper, Theorem 1](../papers/the-leading-cost-of-covering-a-square.pdf#page=1) · [LaTeX](../papers/the-leading-cost-of-covering-a-square.tex) · [How the construction attains the coefficient](#how-the-bands-work)

## Covering excess and packing waste

Write $W(L)$ for the [least uncovered area in a packing](wasted-space.md#the-cost-of-half-a-unit-in-square-packing). For every fixed $0<r<1$, the two unrestricted problems have the [same leading term](../SquarePacking/SquareCovering/SharpComparison.lean) as $k\to\infty$.

```math
C(k+r)\sim W(k+r)\sim K(1-r)^{2/5}k^{3/5}.
```

The coefficient also applies to $C(k+r_k)$ and $W(k+r_k)$ whenever $r_k\to r$ with $0<r<1$. At half-integers it is $K/2^{2/5}=10(2/3)^{3/5}=7.8405268\ldots$. With at most three orientations for the cover, the [order comparison](../SquarePacking/SquareCovering/Comparison.lean) still holds uniformly away from integers.

**Why the grid matters.** For $0<r_k<1$ with $(1-r_k)k^{3/7}\to\infty$, the [relative packing law](wasted-space.md#relative-waste-near-the-next-integer) and the [covering limit](../SquarePacking/SquareCovering/Sharp/Fractions.lean) give the [comparison](../SquarePacking/SquareCovering/SharpComparison.lean#L92)

```math
W(k+r_k)\sim\min\left\lbrace 2kr_k+r_k^2,\;C(k+r_k)\right\rbrace.
```

The first term is the area left over by the $k\times k$ grid. A packing may leave the two new strips empty. A cover must reach every point in them. For every positive sequence $r_k\to0$, however fast, the covering excess satisfies $C(k+r_k)\sim Kk^{3/5}$.

For example, take $L=k+k^{-2}$. For $k\ge3$ the extra area is less than one, so the grid already packs as many tiles as the area bound permits. Thus

```math
W(k+k^{-2})=\frac{2}{k}+\frac{1}{k^4}\longrightarrow0,
\qquad C(k+k^{-2})\sim Kk^{3/5}.
```

[Sharp paper, §8](../papers/the-leading-cost-of-covering-a-square.pdf#page=19) · [Relative waste near the next integer](wasted-space.md#relative-waste-near-the-next-integer)

## Why a tiny increase matters

The [covering count](../SquarePacking/SquareCovering/Basic.lean) is integer-valued and nondecreasing. For each integer $k\ge1$, an increment attaining the minimum works for every smaller positive increment as well. Thus $\Pi(k)$ is the right-hand value at $k$. The size of that neighborhood may depend on $k$. The [inverse relation](../SquarePacking/SquareCovering/Enlargement.lean) gives

```math
S(n)=k\quad\Longleftrightarrow\quad k^2\le n<\Pi(k).
```

**The sharp jump.** Choose $0<\epsilon_k\le 1/k$ inside the interval where $N(k+\epsilon_k)=\Pi(k)$. The added area is at most $2+1/k^2$, while the shortfall to the next integer tends to one. The [covering limit](../SquarePacking/SquareCovering/Sharp/Fractions.lean) therefore gives

```math
\Pi(k)-k^2=C(k+\epsilon_k)+2k\epsilon_k+\epsilon_k^2
\sim Kk^{3/5}.
```

**The same cost in packing.** Write $\delta_k=s(k^2+1)-k$ for the side increase needed to [pack one more tile](adding-squares.md#the-first-extra-square). Enlarging the square adds two strips of area $k\delta_k$ and a corner of area $\delta_k^2$. Since $\delta_k\sim (K/2)k^{-2/5}$, the strips alone account for the leading term. The [two grid thresholds](../SquarePacking/SquareCovering/GridThresholds.lean) satisfy

```math
\boxed{\Pi(k)-k^2\sim Kk^{3/5}\sim 2k\delta_k\sim s(k^2+1)^2-k^2}.
```

The left side counts extra covering tiles. The right side measures extra packing area in units of one tile. The [area comparison](adding-squares.md#extra-packing-area-and-extra-covering-tiles) also holds with $k^2+m$ packed tiles whenever $m$ is eventually positive and $m=o(k^{3/5})$.

**Three orientations.** For $0<\epsilon\le1/2$, the gap to the **next** integer is at least $1/2$. The lower estimate is uniform throughout this interval. The count can only increase for larger increments. For the upper bound, take the right-hand limit in the construction estimate. This keeps its numerical constant, giving $\Pi^{(3)}(k)-k^2\le614400 k^{3/5}$ for every $k\ge1$.

The predicted square-root order in the [Karabash–Soifer conjecture, Problem 5 and Conjecture 14, pp. 36–37](https://www.wfnmc.org/mc20101.pdf#page=10) would give an upper bound of order $\sqrt k$. The [strict-enlargement lower bound](../SquarePacking/SquareCovering/Order.lean) rules this out because $k^{3/5}/\sqrt k=k^{1/10}$ grows without bound.

The uniform upper bound answers the construction part of [SquareMath Q-008](https://squaremath.org/asymptotics.html).

## Largest side for a fixed count

How far does the greatest coverable side $S(n)$ fall short of the area bound $q=\sqrt n$? Put $r=q-\lfloor q\rfloor$ and $A=K/2=10/3^{3/5}$. For unrestricted covers the [additive formula](../SquarePacking/SquareCovering/Inverse/Additive.lean) holds over **all tile counts** as $n\to\infty$.

```math
\boxed{q-S(n)=\min\left\lbrace r,\;Aq^{-2/5}(1-r)^{2/5}\right\rbrace+o(q^{-2/5})}.
```

The grid covers side $\lfloor q\rfloor$, so the shortfall can never exceed $r$. This explains the first term and gives $S(k^2)=k$ exactly. The second term comes from the area saved by shortening the side. A reduction of $u$ saves $2qu-u^2$ units of area. Balancing the leading term $2qu$ against $Kq^{3/5}(1-r)^{2/5}$ gives the factor $K/2$.

For nonsquare counts with $(1-r)q^{3/7}\to\infty$, the [relative formula](../SquarePacking/SquareCovering/Inverse/Relative.lean) gives the sharper conclusion

```math
q-S(n)\sim\min\left\lbrace r,\;Aq^{-2/5}(1-r)^{2/5}\right\rbrace.
```

In this range, a shift of the predicted size is small compared with $1-r$. The [covering cost](../SquarePacking/SquareCovering/Inverse/Trial.lean) therefore keeps its leading term as long as the trial side stays above the grid. The proof tests a slightly smaller side for feasibility and uses [attainment](../SquarePacking/SquareCovering/Attainment.lean) at $S(n)$ for the opposite inequality.

### Below a square count

Suppose $n=k^2-m$. At the best side, $n-S(n)^2$ measures how much of the available tile area is lost to overlap and overhang. Here we count all $n$ tiles, even if fewer suffice to cover that same side. Uniformly for $k^{3/8}\le m\le k$, the [two-sided bounds](../SquarePacking/SquareCovering/Inverse/Deletions.lean) give

```math
n-S(n)^2\asymp
\max\left\lbrace (km)^{3/11},\;k^{1/5}m^{2/5}\right\rbrace.
```

The two powers agree at $m=k^{4/7}$. They come from the [last two ranges of the covering profile](#approaching-an-integer-from-below). Area alone forces the side to decrease by at least $m/(2k)$. The [construction bound](../SquarePacking/SquareCovering/Inverse/DeletionBounds.lean) shows that a decrease of order $m/k$ suffices throughout this range.

**Saving one tile.** For $1\le m\le k^{3/8}$, the [upper bound at the first transition](../SquarePacking/SquareCovering/Inverse/Deletions.lean#L65) still gives $k-S(k^2-m)=O(k^{-5/8})$. In particular,

```math
k-\sqrt{k^2-1}\le k-S(k^2-1)\lesssim k^{-5/8}.
```

The area lower bound is asymptotic to $1/(2k)$. These estimates leave the order of the first side reduction that saves a tile undetermined.

[Sharp paper, §9 and Theorem 2](../papers/the-leading-cost-of-covering-a-square.pdf#page=20) · [Attainment in Lean](../SquarePacking/SquareCovering/Attainment.lean#L80)

## Proof idea

### How the bands work

Leave an upright grid in one corner. Fill a band above it and another to its right, turning the second band by a quarter turn. In the [diagram](assets/covering-bands.svg), each stack consists of three unit squares. At slope $z$ a stack of $m$ squares covers a parallelogram of horizontal width $\sqrt{1+z^2}$ and height $(m-z)/\sqrt{1+z^2}$. Its area is $m-z$. The two hatched triangles together therefore cost exactly $z$ per stack. In the enlarged band $m=3$ and $z=1/4$, so the six stacks use $18$ tiles to cover a central parallelogram of area $16.5$.

The four orange ends are the harder part. **With three orientations**, use upright columns and two fixed tilts throughout the cover. The [paired steps](../SquarePacking/SquareCovering/Construction/Reset.lean) advance exactly two columns and return the cut to the same width. The [ends](../SquarePacking/SquareCovering/Construction/Ends.lean) handle partial steps. For every $L\ge1$ the resulting bound is

```math
C^{(3)}(L)\le
\min\left\lbrace 3L\Delta,\quad 614400\max\left\lbrace \sqrt L,L^{3/5}\Delta^{2/5}\right\rbrace\right\rbrace.
```

[The three-orientation construction, Appendix A](../papers/covering-a-square-with-unit-squares.pdf#page=16) · [Stacks in Lean](../SquarePacking/SquareCovering/Construction/Stacks.lean)

**Reducing the cost of the ends.** Near an integer, the $\sqrt L$ term can dominate. The [finer construction](../SquarePacking/SquareCovering/Profile/Envelope.lean) lets the cut between tilted rows and upright columns change slope. Each [block](../SquarePacking/SquareCovering/Profile/Block.lean) uses a single rectangular array of tile indices for both parts. The [reset estimate](../SquarePacking/SquareCovering/Profile/Reset.lean) controls the accumulated drift, including a [shortened final block](../SquarePacking/SquareCovering/Profile/Run.lean). For a target excess of order $A$, the two [scale constraints](../SquarePacking/SquareCovering/Profile/Scales.lean) become

```math
A^{11}\ge L^6\Delta^3,\qquad A^5\ge L^3\Delta^2.
```

Choose the larger of the two required values of $A$, then use the grid if it costs less. This gives the three ranges above.

**Where the coefficient comes from.** When a cut advances by height $F$ along a wall of slope $z$, its width changes from $W$ to $W+zF$. Keeping both widths in the [area calculation](../SquarePacking/SquareCovering/Sharp/Area.lean) produces a term $qWzF$ for incoming slope $q$. Since $zF$ is nearly one, this cancels the cost $qW$ of shortening the block. The [reset](../SquarePacking/SquareCovering/Sharp/Reset.lean) preserves the width estimate, and [integer slab heights](../SquarePacking/SquareCovering/Sharp/Slabs.lean) avoid repeated rounding costs.

The stacks in the [two bands](../SquarePacking/SquareCovering/Sharp/Board.lean) cost at most $2Lz$ to leading order. Their four ends contribute at most $16\sqrt{2}\Delta z^{-3/2}$ to the same order. Setting $z=a(\Delta/L)^{2/5}$ and [dividing by the common scale](../SquarePacking/SquareCovering/Sharp/Scale.lean) gives the [minimum](../SquarePacking/SquareCovering/Sharp/Minimum.lean)

```math
\min_{a>0}\left(2a+\frac{16\sqrt2}{a^{3/2}}\right)
=K,\qquad a=(12\sqrt2)^{2/5}.
```

[Movable cuts, §§1–6](../papers/covering-a-square-with-unit-squares.pdf#page=2) · [Sharp construction, Appendix C](../papers/the-leading-cost-of-covering-a-square.pdf#page=32)

### Why every cover has excess away from integers

Count all tiles when integrating an identity over whole squares. When a bounded field is needed, give each point to the first tile covering it. For a cover by $n$ tiles, the total area discarded in this change, including overhangs, is exactly $E=n-L^2$. A [periodic stripe test](../SquarePacking/SquareCovering/Lower/Transfer.lean) forces angular energy. In each [unit mesh cell](../SquarePacking/SquareCovering/Lower/Mesh.lean), set $g$ to the tilt of the tile owning its center, measured from upright modulo $\pi/2$. Use zero for centers outside the target. A [row selection argument](../SquarePacking/SquareCovering/Rigidity/Localization.lean) localizes the energy to small values of $g$.

For a band of sampled tilts between $u/2$ and $u$, examine windows of radius comparable to $1/u$. In a [regular window](../SquarePacking/SquareCovering/Rigidity/Regular.lean) the [diagonal Fourier moment](../SquarePacking/SquareCovering/Rigidity/Moment.lean) is small. Hence the horizontal and vertical tile-center phases cannot both have averages close to unit modulus. [Transport from the walls](square-covering-transport.md) limits how often those averages can lose magnitude on a section. For sufficiently small $u>0$ and $A\ge\max(1,E)$ the [band estimate](../SquarePacking/SquareCovering/Rigidity/TransportBound.lean) is

```math
u^2\big|\lbrace u/2<g\le u\rbrace\cap[0,L]^2\big|
\lesssim A+A^2\sqrt u+A^3u^2.
```

To see the exponent, suppose $E\le B^3$ with $B=dL^{1/5}$ for small fixed $d>0$. [Summing the relevant bands](../SquarePacking/SquareCovering/Rigidity/Bands.lean) below $B^{-2}$ bounds the localized energy by $O(B^5)$. The stripe test now gives $L\Delta\lesssim B^5=d^5L$, impossible for $\Delta\ge\delta$ once $d$ is small enough.

**Recovering the middle range.** Summing the $A$ term separately over many bands can introduce a logarithm. Instead, a [smooth cutoff](../SquarePacking/SquareCovering/Profile/Product.lean) filters the tilts at successive scales. Each level charges only the part of the local tilt variation between consecutive thresholds, so these costs telescope. A [second diagonal test](../SquarePacking/SquareCovering/Profile/Grid.lean) compares tile centers with the fixed upright grid. An [affine test on whole tiles](../SquarePacking/SquareCovering/Profile/Linear.lean) controls the resulting [phase error](../SquarePacking/SquareCovering/Profile/Phase.lean).

Combining the two estimates gives the [one-sided inequality](../SquarePacking/SquareCovering/Profile/Gap.lean) for $E=C(L)$ and $L\ge1$,

```math
L\Delta\lesssim E+\min\left\lbrace \frac{E^{11/3}}{L},\frac{E^{5/2}}{\sqrt L}\right\rbrace.
```

Either $E$ already has at least the order of the grid cost, or **both** nonlinear terms must be large enough to account for $L\Delta$. Solving those inequalities gives exactly the two powers from the construction.

[Order lower bound, §§7–14](../papers/covering-a-square-with-unit-squares.pdf#page=8) · [Transport proof in Lean](square-covering-transport.md)

### What changes for the sharp coefficient

**Keeping the factor two.** The [segment estimate](../SquarePacking/SquareCovering/Lower/Segment.lean) bounds the projection loss by $(\alpha^2+\alpha^4)/2$. Replacing this with $\alpha^2$ would lose the coefficient. Instead, [compare nearby rows](../SquarePacking/SquareCovering/Sharp/RowChange.lean) within each block and [test all blocks containing a low-energy row together](../SquarePacking/SquareCovering/Sharp/BadRows.lean). This charges excess only once. A [wide enough block](../SquarePacking/SquareCovering/Sharp/RowScale.lean) lets the first angular moment control the averaging error. On the retained rows the quartic term is negligible, so a loss of $\Delta$ requires squared tilt of at least $(2-o(1))\Delta$.

**Following the phase through overlaps.** A path can cross the boundary between two owners while remaining inside both tiles. The [transport argument](../SquarePacking/SquareCovering/Sharp/Transport.lean) therefore sums the phase contributions of all incident tiles. Multiplicity $m$ leaves a background coefficient $1-m$, whose absolute value is paid for by excess. The [local affine estimate](../SquarePacking/SquareCovering/Sharp/AffineModel.lean) instead uses a product of unit phases. Its trace bound holds on every horizontal subinterval of the inner box. [Passing to the full phase](../SquarePacking/SquareCovering/Sharp/FullTrace.lean) adds a trace error with a controlled integral over the centers. [Removing multiple coverage at all three sample points](../SquarePacking/SquareCovering/Sharp/CleanColumns.lean) transfers the ratios back to the full phase.

**Moving the test interval.** Follow its two ends along the flow. The [phase estimate](../SquarePacking/SquareCovering/Sharp/MovingWindow.lean) carries a fitted slope forward or backward in time. Its error depends on the excess near the swept region, with no extra factor for the duration. This lets us [compare fits at two sections](../SquarePacking/SquareCovering/Sharp/SharedSlope.lean) even when their intercepts differ. If the local excess gets large, a [restart](../SquarePacking/SquareCovering/Sharp/WindowRestart.lean) can also stop neighboring intervals. The cost estimate includes those neighbors.

**Comparing the two paths.** Control the flow on [two intervals of starting labels](../SquarePacking/SquareCovering/Sharp/PathSpacing.lean). The smaller interval pays for [phase errors in a moving box](../SquarePacking/SquareCovering/Sharp/MovingBox.lean). The larger one controls the separation between the two paths. Each [endpoint map](../SquarePacking/SquareCovering/Sharp/SampleArea.lean) sends area to a measure with bounded density. This is what lets the [pair estimate](../SquarePacking/SquareCovering/Sharp/CoveringPairs.lean) apply even though the two heights depend on one another.

**Paying for a rise and a return.** A [long window](../SquarePacking/SquareCovering/Sharp/RetainedGrid.lean) tracks the tilt along the second path. Its clipped profile is small at the sampled column and at the exterior end. Reaching a peak and coming back therefore costs at least [twice the rise](../SquarePacking/SquareCovering/Sharp/PeakCharge.lean). For the vertical comparison, [short windows](../SquarePacking/SquareCovering/Sharp/ShortSelection.lean) restart when the local cost gets too large. Their [variation measure](../SquarePacking/SquareCovering/Sharp/VariationMeasure.lean) includes the jumps at both ends. The [sum over the two spans](../SquarePacking/SquareCovering/Sharp/SpanSum.lean) counts the horizontal variation once and uses disjoint regions for the vertical measure.

**Counting an overlap once.** Where two staggered rows meet, trim the ends of each contact. The covering condition puts the upper tile's bottom face below or level with the lower tile's top face on the trimmed interval. Each [intersection strip](../SquarePacking/SquareCovering/Sharp/ContactOverlap.lean) is covered by exactly those two tiles, even in the completion outside the board. The [strips are disjoint](../SquarePacking/SquareCovering/Sharp/StripFamily.lean) across both axes. If their union has area $V$, remove its indicator from the excess density. The [remaining mass](../SquarePacking/SquareCovering/Sharp/UnusedExcess.lean) is exactly $C(L)-V$. It pays for the long contacts in both directions. Integrating their smoothing kernels preserves this charge even when the smoothed regions overlap.

[Sharp lower bound, §§1–7](../papers/the-leading-cost-of-covering-a-square.pdf#page=2) · [Affine phase, Appendix A](../papers/the-leading-cost-of-covering-a-square.pdf#page=21) · [Overlap accounting, Appendix B](../papers/the-leading-cost-of-covering-a-square.pdf#page=25)

## Tilt on straight sections

Take an optimal unrestricted cover. At each point of a row or column, choose a tile covering it and let $\alpha$ be its angle from upright, measured in radians modulo a quarter turn. When $L\to\infty$ and $\Delta L^{5/8}\to\infty$, for every $\epsilon>0$ there is eventually a set of coordinates of length at most $\epsilon L$ outside which

```math
\int_0^L \alpha(x,y)^2\,dx\ge(2-\epsilon)\Delta,
\qquad
\int_0^L \alpha(y,x)^2\,dx\ge(2-\epsilon)\Delta.
```

The [same exceptional set](../SquarePacking/SquareCovering/Sharp/Sections.lean) works for both axes and every measurable choice of tiles on overlaps. This reaches into the middle range of the profile. It also applies arbitrarily close above an integer, where $\Delta$ approaches one. The factor $2$ measures angular energy. The [variation estimates below](#one-excess-budget-for-both-directions) turn this energy into a sharp lower bound on the number of tiles in the last range.

### Which tilts carry the energy?

In the last range $\Delta L^{3/7}\ge 1$, put $d=(\Delta/L)^{2/5}$. Give each point to the first tile covering it, cap its angle at a chosen scale, and smooth the angular field. Write $g$ for the magnitude of this [smoothed vector](../SquarePacking/SquareCovering/Sharp/Oscillation.lean). For every $\epsilon>0$ there is an $\eta>0$ such that every sufficiently large optimal cover satisfies

```math
\int_{\mathbb R^2}\min(g,\eta d)^2\le \epsilon\Delta L.
```

In particular, [tilts below this threshold](../SquarePacking/SquareCovering/Sharp/LowEnergy.lean) contribute at most $\epsilon\Delta L$. The proof bounds the area where the owner's inclination lies between $u$ and $4u$ by [a constant times $C(L)^2/u^{3/2}$](../SquarePacking/SquareCovering/Sharp/TiltBand.lean) for $0<u\le 1/256$ and $C(L)\sqrt u\ge1$. Summing these [bands](../SquarePacking/SquareCovering/Sharp/Moments.lean) also controls how far a path following the tilt can travel.

There is a second way to observe this scale. Write $G_1$ for the signed component of the vector and $H$ for the horizontal phase of the completed cover. On most straight columns, a vertical shift $h$ with $|h|\le 1/d$ gives

```math
\frac{H(x,y+h)}{H(x,y)}=\exp(-2\pi i h G_1(x,y))+o(1).
```

The [ratio theorem](../SquarePacking/SquareCovering/Sharp/OptimalRatio.lean) fixes a tilt range $a d\le g\le T d$ with $0<a<T$. A cap of at least $2(T+a)d$ and at most $\pi/8$ suffices. For each prescribed shift, both signs work outside the same exceptional columns of total width $o(L)$ and exceptional heights of length $o(L\sqrt d)$ per retained column. The denominator has modulus one there.

### Comparing two moving rows

Start two paths at heights $y$ and $y+h$ on the same column and follow the smoothed horizontal flow. Write $g_1(t,y)$ and $g_2(t,y)$ for the tilt magnitudes along them. Their initial separation can be as large as $1/d$. How different can the tilts be when both are of order $e=\sqrt d$?

Fix $0<a<T$ and $\epsilon>0$. In the last range, for sufficiently large $L$ and a cap between $4e^{17/24}$ and $1/4$, the [sampled comparison](../SquarePacking/SquareCovering/Sharp/SamplePairs.lean) gives

```math
\iint_A |g_2(t,y)-g_1(t,y)|\,dt\,dy
\le \epsilon\,\frac{C(L)}{e^2}.
```

Here $A$ keeps the pairs with both tilts in $[ae,Te]$. On each column, exclude a set of heights of length $O(C(L)e^{-23/24}+e^{-13/12})$. Both starting heights must lie in $[0,L]$ and avoid that set. The [same exclusions](../SquarePacking/SquareCovering/Sharp/SampleRows.lean) work for either sign of $h$ and for travel to either side of the square.

### One column for both spans

A tilt difference can also come from one large tilt paired with a small one. To handle these pairs, [choose a column](../SquarePacking/SquareCovering/Sharp/OneColumn.lean) and a set of heights $S$ carrying the required angular energy. Start at $y\in S$ and pair it with $y+h$ or $y-h$ according to the sign of the column tilt. Reverse the choice when following the paths to the opposite wall. [One set of exclusions](../SquarePacking/SquareCovering/Sharp/SpanLaunch.lean) works for both trips.

The [two-span estimate](../SquarePacking/SquareCovering/Sharp/TwoSpans.lean) bounds twice the first moment $`\int_S |G_1(x,y)|\,dy`$ using horizontal and vertical variation. Lean keeps the shift, cutoffs and errors explicit. The estimate requires profiles satisfying the width, variation and sampling conditions. The same excess must pay for both directions.

### One excess budget for both directions

In each direction, split the variation of the long profiles at a height $\mu$. Write $B_i$ for the variation below the cut and $T_i$ for the variation above it, each multiplied by the nominal window width. Let $N_i$ be the variation on the short windows, measured at the actual width and including the jumps at both ends.

Before normalization, the [six-cost bound](../SquarePacking/SquareCovering/Sharp/SixCosts.lean) holds for every cut and both axes together in an optimal unrestricted cover. Given $0<\epsilon\le 1$, choose the contact thresholds first. For [admissible profiles](../SquarePacking/SquareCovering/Sharp/AxisProfiles.lean) with sufficiently small tilt cap, taper fraction at most $\epsilon/100$ and sufficiently large restart threshold,

```math
B_v+B_h+T_v+T_h+N_v+N_h \le (2+3\epsilon)\,C(L).
```

The [profile construction](../SquarePacking/SquareCovering/Sharp/ChooseAxis.lean) uses the excess swept out by each long window to set its error allowance. Reflecting across the diagonal preserves the profiles and exchanges the roles of the axes. In particular, the two possible comparisons use the **same six costs**. Their totals are

```math
B_v+T_h+N_v
\qquad\text{and}\qquad
B_h+T_v+N_h.
```

[Choose the smaller total](../SquarePacking/SquareCovering/Sharp/CheapDirection.lean). It costs at most half the joint budget. Call the chosen order vertical first and write $X=L^{3/5}\Delta^{2/5}$. We can assume $C(L)\le 20X$, since otherwise the desired lower bound already holds.

Fix $0<q<1$ and use $\epsilon=q$ in the budget. Set $a=B_v/(2X)+q$. The [two-span comparison](../SquarePacking/SquareCovering/Sharp/FiniteLower.lean) gives $T_h$ and $N_v$ the same coefficient by choosing the scaled peak threshold $\sqrt{8a}$. For sufficiently large $L$ in the last range, the [error estimates](../SquarePacking/SquareCovering/Sharp/PriceMinimum.lean) give

```math
4(1-q)\le \frac{a\sqrt{8a}}{16}\frac{T_h+N_v}{X}.
```

Adding back the low variation gives

```math
\frac{B_v+T_h+N_v}{X}
\ge 2(a-q)+(1-q)\frac{16\sqrt{2}}{a^{3/2}}
\ge (1-q)K-2q.
```

The last step uses the [same minimum as the construction](../SquarePacking/SquareCovering/Sharp/Minimum.lean),

```math
K=\min_{a>0}\left(2a+\frac{16\sqrt{2}}{a^{3/2}}\right)
=\frac{20}{3^{3/5}}.
```

Comparing with half the joint budget and letting $q$ decrease to zero gives the lower coefficient. The margin $q$ keeps $a$ positive throughout the calculation, even if $B_v/X$ tends to zero.

## Verification

Lean proves both directions of the [three-range order theorem](../SquarePacking/SquareCovering/Profile/Order.lean) from the geometric definition of a cover. [Sharp.Limits](../SquarePacking/SquareCovering/Sharp/Limits.lean) combines the [construction](../SquarePacking/SquareCovering/Sharp/Upper.lean) and the [lower bound](../SquarePacking/SquareCovering/Sharp/ProfileLower.lean) to prove the relative limit and uniform additive formula. Each bound is proved independently. [Strict](../SquarePacking/SquareCovering/Strict.lean) and [Order](../SquarePacking/SquareCovering/Order.lean) give the count and side results. [Fractions](../SquarePacking/SquareCovering/Sharp/Fractions.lean) specializes the limits to moving fractional parts. [Sharp.Enlargement](../SquarePacking/SquareCovering/Sharp/Enlargement.lean) proves the sharp jump using only covering estimates.

The [inverse formulas](#largest-side-for-a-fixed-count) use the covering limits directly. The [deletion estimates](#below-a-square-count) use the three-range order theorem and are independent of the sharp coefficient. [Comparison](../SquarePacking/SquareCovering/Comparison.lean), [SharpComparison](../SquarePacking/SquareCovering/SharpComparison.lean) and [GridThresholds](../SquarePacking/SquareCovering/GridThresholds.lean) bring in the packing bounds.

[Try the Lean statements](lean.md#square-covering) or [compare the proofs by claim](verification.md#square-covering), including where Lean establishes the window hypotheses. The [Python checks](../verification/external/square-covering/README.md) independently test sample rows, columns, areas and resets. No covering theorem depends on these samples.

[Sources and adaptations](projects.md#from-packing-to-covering) · [Mathematical references](references.md#square-covering)

The current, diagonal Fourier test and stripe method adapt arguments from [*Wasted area in a square packed with unit squares*](https://hexagonmath.org/pdf/2611.01452v1), an anonymous manuscript contributed by Alex Gerko under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The movable cuts, choice of scales, smooth cutoffs and fixed-grid test adapt ideas from [X. Li’s three-phase packing bounds](https://github.com/lixc21/square-packing/tree/4070f3cc76f126a5db341c4f28f7589e13ab83e0) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)), as described in the [Squares Project review](https://github.com/jlevy/squares/blob/main/docs/project/reviews/review-2026-12-30-li-1506-three-phase-waste.md). The covering proof establishes its estimates directly, accounting for overlap and overhang.
