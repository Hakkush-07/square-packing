# Orientations and tilt in square packing

[All results](../README.md#results) · [Unrestricted square packing](square-packing.md) · [Papers](../papers/README.md) · [Verification](#verification)

How many different angles does an efficient packing need? At half-integer sides the answer for **optimal order of waste** is three. Whether a bounded number of orientations always suffices for the **exact maximum tile count** remains open here.

These results come from three working manuscripts. Lean proves the waste orders away from integers, the sharp two-orientation laws on both sides of an integer, and the cost of adding the first $k$ tiles to a $k$ by $k$ grid for every orientation budget. The [verification table](#verification) also covers compression, deletions and tilt estimates.

Count orientations modulo a quarter turn. For example, $+\theta$ and $-\theta$ count separately when $0<\theta<\pi/4$. The **inclination** of a tile is the absolute value $\alpha_Q$ of its representative in $[-\pi/4,\pi/4)$. Thus the two orientations in this example have the same inclination.

For a packing of $N$ unit squares in a square of side $L$, let $E=L^2-N$. Write $W_j(L)$ for the least waste with at most $j$ freely chosen orientations and $s_j(N)$ for the least feasible side under the same restriction. On this page the subscript counts orientations. The ambient dimension is always two. Write $W_\infty=W$ for unrestricted waste.

## The cost of limiting orientations

Fix $0<\delta\le1/2$ and suppose $\mathrm{dist}(L,\mathbb Z)\ge\delta$. As $L$ grows, the minimum waste has the following orders.

| Available orientations | Minimum waste | One choice attaining the order |
| --- | --- | --- |
| One | $\Theta_\delta(L)$ | Upright grid |
| Two | $\Theta_\delta(L^{2/3})$ | Grid and one tilt of order $L^{-1/3}$ |
| Three or more | $\Theta_\delta(L^{3/5})$ | Grid and tilts $-\theta,+\gamma$ with $\theta\asymp L^{-2/5}$ and $\gamma\asymp L^{-1/5}$ |

The upper bounds hold for all sufficiently large real $L$. The lower bounds allow every angle to depend on $L$. For fixed $0<r<1$, the ratio $W_2(k+r)/W_\infty(k+r)$ therefore grows like $k^{1/15}$. At integer sides a grid has zero waste.

**Why two orientations cost more.** Write $`p=L\,\mathrm{dist}(L,\mathbb Z)`$. For one orientation a [chord argument](../SquarePacking/WastedSpace/Chords.lean#L122) gives $E\gtrsim p$. With two orientations it gives $bp\lesssim E$, where $b$ is the largest inclination. For small $b$ a [Fourier estimate](../SquarePacking/WastedSpace/BoundedTilt/Energy.lean#L68) gives $p\lesssim E+bE^2$. Combining the inequalities yields $E\gtrsim\min\lbrace p,p^{2/3}\rbrace$. If $b$ is bounded away from zero the chord bound alone suffices.

**Why the third orientation helps.** Place an integer grid in a corner and fill the two remaining bands with parallel stacks. A quarter turn lets the second band reuse the tilt of the first. For bands of width $h$, the stacks lose $O(L/\sqrt h)$ area. Filling the ends with upright cells costs $O(h)$, giving $h\asymp L^{2/3}$ for two orientations. Two staircase layers reduce the cost of the ends to $O(h^{3/4})$. Balancing the costs now gives $h\asymp L^{4/5}$ and waste $O(L^{3/5})$.

![A block of 2,041 squares. Teal squares have the same inclination in both layers. In the enlarged rows, the line through the starting vertices changes slope.](../docs/assets/three-orientation-block.svg)

The block shown has 2,041 tiles, with $q=8$ and width offset $1/2$ in the [exact check](../verification/external/orientations/README.md#staircase-blocks). The dots mark the starting vertices. In the upper layer the next tile advances one unit along its edge and slides a little in the perpendicular direction. This changes the slope of the row of starting vertices while preserving the tile orientation. The row count resets the output width to the interval needed by the next block.

**A fixed set of angles.** If every nonzero inclination is at least $\theta_0>0$, then at $L=k+r$, $0<r<1$, the projection bound limits the measure of heights meeting tilted tiles to $CE/\theta_0$. Almost every other horizontal line loses at least $r$, since its covered length is integral. Hence

```math
E\ge \frac{r\theta_0 L}{\theta_0+Cr}.
```

Thus a fixed finite set of orientations forces linear waste at any fixed nonzero fractional part.

[Three orientations suffice for optimal-order square packing](../papers/three-orientations-suffice-for-optimal-order-square-packing.pdf) · [LaTeX](../papers/three-orientations-suffice-for-optimal-order-square-packing.tex) · [Block checks](../verification/external/orientations/README.md#staircase-blocks)

## Two orientations near integers

For large integers $k$ and $0<r\le1/2$ the two sides have different transition scales. The implied constants are uniform in $r$.

| Side | Minimum waste with at most two orientations | Where the terms balance |
| --- | --- | --- |
| $k+r$ | $\asymp\min\lbrace kr,k^{2/3}\rbrace$ | $r=k^{-1/3}$ |
| $k-r$ | $\asymp\max\lbrace \sqrt k,(k^2r)^{1/3}\rbrace$ | $r=k^{-1/2}$ |

Above $k$, the sign of the transported phase forces nearly a full turn on most lines once the waste is much smaller than $kr$. Below $k$, even a tiny shortening prevents a horizontal line from crossing $k$ full tile widths. Controlling the contribution of short chords near tile corners gives the square-root obstruction.

**A second proof above $k$.** Lean uses the [summed signed estimate](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L155) for very small $r$. If $E$ is smaller than a sufficiently small multiple of $kr$, at least $kr$ extra tiles fit and the chord bound gives $b\lesssim E/k$. The signed estimate charges the extra count to $809r$ times the angular energy $A$, so $k\le809A$. The bound $A\lesssim E+bE^2$ now gives $E\gtrsim k^{2/3}$. For larger $r$ the estimate away from integers applies.

**The lower bound below $k$.** For $L=k-r$, Lean combines the [middle-height chord count](../SquarePacking/WastedSpace/TwoOrientationBelow/Sections.lean) with a [weighted Fourier estimate](../SquarePacking/WastedSpace/TwoOrientationBelow/Separation.lean#L112). For sufficiently large $k$ they give [two inequalities](../SquarePacking/WastedSpace/TwoOrientationBelow/Height.lean#L216) for every packing with at most two orientations,

```math
L\lesssim E^2,\qquad rL\lesssim E+E^3/L.
```

The first forces $E\gtrsim\sqrt k$ for every positive shortfall. Multiplying the second by $L$ and using the first gives $rk^2\lesssim E^3$. This is where the larger term takes over when $r>k^{-1/2}$.

**Why the shortfall matters.** Below $k$, set $u=\max\lbrace \sqrt{k},(k^2r)^{1/3}\rbrace$ and $n=\lceil u\rceil$. Use an upright core of side $k-n$ and bands of height $h=n-r$. A stack of $n$ squares tilted by $\theta$ has height $n\cos\theta+\sin\theta$. To fit it exactly, solve $h^2(1+t^2)=(n+t)^2$ with $t=\tan\theta>0$. The [short-stack proof](../SquarePacking/WastedSpace/Staircase/Short.lean) finds a solution with $t\le16u/k$ for all sufficiently large $k$. Both the cost of the stacks, $O(kt)$, and the cost of filling the ends, $O(h)$, are then $O(u)$.

**Strict compression.** The fewest deletions from $k^2$ that allow a side strictly below $k$ have order $\sqrt k$. The same order holds if one direction must be upright. For unrestricted orientations the corresponding order is [$k^{3/8}$](square-packing.md#the-cost-of-shrinking-a-perfectly-tiled-square). More generally, uniformly for integers $1\le m\le k$,

```math
s_2(k^2-m)^2-(k^2-m)\asymp
\min\{m,\max\{\sqrt k,(km)^{1/3}\}\}.
```

[Two-orientation square packing near integers](../papers/two-orientation-square-packing-near-integers.pdf) · [LaTeX](../papers/two-orientation-square-packing-near-integers.tex)

## Adding tiles to a grid

The order of the waste alone cannot tell us when the first extra tile fits. The signed weight in *Tilt scales and one extra square* gives a separate obstruction. For integers $1\le m\le k$ the side increments have the following orders.

| Orientations | $s_j(k^2+m)-k$ |
| --- | --- |
| One | $\Theta(1)$ |
| Two | $\Theta(k^{-1/3}+m/k)$ |
| Three or more | $\Theta(k^{-2/5}+m/k)$ |

At side $k+r$, the exact maximum is $k^2$ throughout $0\le r<c$ with one orientation and $0\le r<c k^{-1/3}$ with two, for an absolute $c>0$. The two-orientation upper bound uses an upright grid and a single chosen tilt. The lower bound allows both angles to vary.

Why does a second orientation make such a difference? For sufficiently small $r>0$, any packing beating the grid must contain **two distinct signed orientations** within $O(r)$ of upright. It must also have maximum inclination $b$ satisfying $b^2kr\gtrsim1$. With only two orientations, $b=O(r)$, so $kr^3\gtrsim1$. With three or more, the [unrestricted lower bound](square-packing.md#adding-squares-to-a-grid) gives the sharp order. [Proof guide](../docs/wasted-space.md#adding-tiles-with-one-or-two-orientations)

## How many tiles must turn?

Suppose $E\le C L^{3/5}$ and $\mathrm{dist}(L,\mathbb Z)\ge\delta>0$. Even with arbitrarily many orientations, [both populations occur in the same packing](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L167). Each scale means an interval between two fixed positive multiples of the displayed inclination. Constants may depend on $C,\delta$.

| Inclination scale | Required count | General upper bound in the interval |
| --- | --- | --- |
| $L^{-2/5}$ | $\Omega(L^{9/5})$ | $O(L^{9/5})$ |
| $L^{-1/5}$ | $\Omega(L^{6/5})$ | $O(L^{3/2})$ |

The [same two counts hold uniformly above a grid](../SquarePacking/WastedSpace/TiltScales/Near.lean#L63) at $L=k+r$, $0<r\le1/2$, if $N>k^2$ and $E\le C L^{3/5}$. In particular, [one extra tile suffices](../SquarePacking/WastedSpace/TiltScales/Near.lean#L114) when $r=O(k^{-2/5})$. In this range the waste bound follows from area. The condition $N>k^2$ matters because an upright grid can also meet the waste bound for small $r$.

**Two or three orientations.** Away from integers, order the distinct signed orientations by increasing inclination. With two orientations and $E=O(L^{2/3})$, the second occurs $\Theta(L^{5/3})$ times at inclination $\asymp L^{-1/3}$. With three and $E=O(L^{3/5})$, the second occurs $\Theta(L^{9/5})$ times and the third between $\Omega(L^{6/5})$ and $O(L^{7/5})$ times. In both cases the least inclination is $O(L^{-1/2})$.

**Which counts occur?** Choose any $Z$ between $L^{6/5}$ and $L^{7/5}$. For every sufficiently large real $L$, there is a three-orientation packing with $E=O(L^{3/5})$, $N_2\asymp L^{9/5}$ and $Z/12\le N_3\le80Z$. Replacing a rectangle of upright tiles by stacks at the larger tilt changes the count without introducing a new angle. The same range is possible with [exactly $k^2+1$ tiles](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L211) at $L=k+2000k^{-2/5}$. These examples leave the counts in exact maximizers open.

**The upper tail.** Write $T(x)$ for the number of tiles of inclination at least $x$. For $E\le C L^{3/5}$, with no condition on the fractional part,

```math
T(x)\lesssim_C L^{6/5}x^{-3/2},
\qquad L^{-2/5}\le x\le\pi/4.
```

For each chosen $x$ in this range, a packing with at most five orientations attains the bound up to a constant factor even counting only tiles of inclination exactly $x$. Choosing $x$ to equal the original staircase tilt $\gamma\asymp L^{-1/5}$ gives $\Theta(L^{3/2})$ such tiles with at most four orientations.

**When four orientations are necessary.** If $T(x)$ reaches the upper order for sufficiently small $x$ in this range, at least order $L^{3/5}x^{-3/2}$ tiles must have inclination comparable to $\sqrt{x}$. At $x=L^{-1/5}$ this forces $\Omega(L^{9/10})$ tiles at scale $L^{-1/10}$, for every fractional part of $L$. These tiles, the two populations in the table and a nearly upright tile give four distinct inclinations. This applies both away from integers and in the above-grid range just described.

## Sharp counts at several thresholds

How many orientations suffice to attain the upper tail at several thresholds **in the same packing**? Fix a finite set $\mathcal B\subset(0,2/5]$. Require $E=O(L^{3/5})$ and

```math
T(L^{-\beta})\asymp L^{6/5+3\beta/2}
\qquad(\beta\in\mathcal B).
```

For all sufficiently large sides a fixed positive distance from the integers, the **minimum number of signed orientations** is

```math
1+\left|\{2/5,1/5\}\cup\mathcal B\cup\{\beta/2:\beta\in\mathcal B\}\right|.
```

The same minimum holds with exactly $k^2+1$ tiles at $L=k+Dk^{-2/5}$ for every fixed $D\ge2000$ and sufficiently large $k$. The choice $D=2000$ works for every fixed finite target set. The starting size and the constants in the counts may depend on the set. Angles can vary with the side.

Each target $\beta$ forces inclinations at scales $L^{-\beta}$ and $L^{-\beta/2}$. The two mandatory scales are always present, and one nearly upright tile accounts for the extra orientation. When two exponents coincide, the construction reuses the same signed angle. The count includes every tile at or above the threshold.

| Target exponents | Exponents beyond the mandatory pair | Minimum orientations |
|---|---|---:|
| $2/5$ | None | 3 |
| $1/5$ | $1/10$ | 4 |
| $1/3$ | $1/3,1/6$ | 5 |
| $1/3,1/6$ | $1/3,1/6,1/12$ | 6 |
| $1/3,1/4$ | $1/3,1/6,1/4,1/8$ | 7 |

With $m\ge3$ orientations, the **maximum is $m-2$ distinct fixed exponents**. Only the first $m-2$ terms of $2/5,1/5,1/10,\ldots$ attain that maximum. Each successive halving reuses one scale and costs just one new orientation. [Theorem 12 and Corollary 13](../papers/tilt-scales-and-one-extra-square.pdf#page=22) · [Proof guide](../docs/wasted-space.md#sharp-counts-at-several-thresholds)

[Tilt scales and one extra square](../papers/tilt-scales-and-one-extra-square.pdf) · [LaTeX](../papers/tilt-scales-and-one-extra-square.tex) · [Signed weight checks](../verification/external/orientations/README.md#signed-tile-margin)

## Verification

| Claim | Evidence |
| --- | --- |
| Staircase and waste | Lean constructs [both layers](../SquarePacking/WastedSpace/Staircase/), proves containment and disjointness, [repeats the blocks](../SquarePacking/WastedSpace/Staircase/Ends.lean) and [assembles two bands](../SquarePacking/WastedSpace/Staircase/Bands.lean). It gives [$W_2(L)\le36L^{2/3}$](../SquarePacking/WastedSpace/Orientations.lean#L115) for $L\ge4000000^3$ and [$W_3(L)\le1800L^{3/5}$](../SquarePacking/WastedSpace/Orientations.lean#L125) for $L\ge2000^5$. The [two-sided estimate](../SquarePacking/WastedSpace/Orientations.lean#L150) includes all $j\ge3$ and unrestricted waste away from integers. |
| One or two freely chosen orientations | Lean proves the [signed chord bound](../SquarePacking/WastedSpace/Chords/Obstruction.lean#L119), the [one-orientation bounds](../SquarePacking/WastedSpace/Chords.lean#L105) and [$W_2\gtrsim\min\lbrace p,p^{2/3}\rbrace$](../SquarePacking/WastedSpace/TwoOrientationLower.lean#L86). The [two-sided theorem](../SquarePacking/WastedSpace/TwoOrientationLower.lean#L110) gives the sharp order away from integers. |
| Fixed finite set of orientations | Lean proves the [explicit lower bound for a gap above zero](../SquarePacking/WastedSpace/FixedOrientations.lean#L74) and its [linear consequence](../SquarePacking/WastedSpace/FixedOrientations.lean#L145) for every fixed finite set. |
| Two orientations near integers | Lean proves matching bounds [above](../SquarePacking/WastedSpace/TwoOrientationAbove.lean#L79) and [below](../SquarePacking/WastedSpace/TwoOrientationBelow.lean#L63) $k$. Both constructions use an upright direction and at most one tilt, for [$k+r$](../SquarePacking/WastedSpace/TwoOrientations.lean#L22) and [$k-r$](../SquarePacking/WastedSpace/TwoOrientations.lean#L94). |
| Deletions with two orientations | Lean proves [strict compression costs $\Theta(\sqrt k)$ deletions](../SquarePacking/WastedSpace/TwoOrientationBelow.lean#L100), including an upright construction. For [each $0\le m\le k$](../SquarePacking/WastedSpace/TwoOrientationBelow.lean#L138) it bounds the waste of every feasible packing from below and constructs one with exactly $k^2-m$ tiles for the upper bound. |
| Extra tiles | Lean proves matching bounds with one orientation ([lower](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean#L128), [upper](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean#L145)), two ([lower](../SquarePacking/WastedSpace/OrientationThreshold.lean#L21), [upright construction](../SquarePacking/WastedSpace/OrientationThreshold.lean#L121)) and every $j\ge3$ ([lower](../SquarePacking/WastedSpace/GridThreshold.lean#L437), [upper](../SquarePacking/WastedSpace/OrientationThreshold.lean#L162)). |
| Beating the grid | Lean proves the exact grid intervals for [one](../SquarePacking/WastedSpace/OrientationThreshold.lean#L60) and [two](../SquarePacking/WastedSpace/OrientationThreshold.lean#L69) orientations. The [two small orientations](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean#L80) and [maximum inclination](../SquarePacking/WastedSpace/OrientationThreshold/Cap.lean#L23) results allow any number of angles. |
| Tilt scales | Lean proves a [lower bound on the largest inclination](../SquarePacking/WastedSpace/TiltScales.lean#L31) for any number of orientations. Away from integers, $E=O(L^{2/3})$ with at most two orientations forces [two distinct inclinations](../SquarePacking/WastedSpace/TiltScales.lean#L189). The larger is $\asymp L^{-1/3}$ on $\Theta(L^{5/3})$ tiles and the smaller is $O(L^{-1/2})$ on $L^2-\Theta(L^{5/3})$ tiles. [Proof guide](../docs/wasted-space.md#counting-the-two-orientations) |
| Simultaneous populations | Lean proves [both lower counts](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L167) in disjoint intervals away from integers. The [proof](../docs/wasted-space.md#two-inclination-intervals) uses separate cutoffs for the transport velocity and the phase rate. |
| Above an integer grid | Lean proves [Theorem 8 and Corollary 9](../SquarePacking/WastedSpace/TiltScales/Near.lean#L63) for any number of orientations. When $r$ and $kr^3$ are small, beating the grid forces [$\Omega(r^{-4})$ displaced tiles](../SquarePacking/WastedSpace/TiltScales/Obstruction.lean#L186) and [$\Omega(r^{-3/2})$ uncovered area outside the slits](../SquarePacking/WastedSpace/TiltScales/OffSlit.lean#L94). [Proof guide](../docs/wasted-space.md#tilted-tiles-above-a-grid) |
| Three orientations | Lean proves [the counts for all three orientations](../SquarePacking/WastedSpace/TiltScales/ThreeOrientations.lean#L76) away from integers, including $N_2\le L^2-N_1\le 2N_2$. [Proof guide](../docs/wasted-space.md#counting-the-three-orientations) |
| Matching examples | Lean constructs the [full range of three-orientation counts](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L190), including [prescribed totals](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L174). It attains the upper tail with [five orientations](../SquarePacking/WastedSpace/TiltScales/TailSharpness.lean#L92) and with [four at the larger tilt](../SquarePacking/WastedSpace/TiltScales/TailSharpness.lean#L110). [Proof guide](../docs/wasted-space.md#constructing-the-populations) |
| Total number $T_+$ of nonupright tiles | [Lean](../SquarePacking/WastedSpace/TiltCounts.lean#L101) proves $p^3\lesssim E^2(p+T_+)$ for $`p=L\,\mathrm{dist}(L,\mathbb Z)`$. At half-integer sides, $E=O(L^{3/5})$ thus requires $T_+=\Omega(L^{9/5})$. |
| Upper tail | [Lean](../SquarePacking/WastedSpace/TiltCounts.lean#L168) proves $T(s^2)s^3\lesssim R^2$ for rectangles with $R\ge\max(1,E)$, $s>0$ and $Rs^3\ge1$. Take $s=\sqrt{x}$ and $R=\max(1,C)L^{3/5}$. |
| Fourth inclination | Lean proves [the implication at scale $\sqrt{x}$](../SquarePacking/WastedSpace/TiltScales/Fourth.lean#L157), the [count at $L^{-1/10}$](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L28) and the need for four orientations [away from integers](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L128) and [above a grid](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L142). [Proof guide](../docs/wasted-space.md#when-a-fourth-inclination-is-necessary) |
| Simultaneous tails | Lean proves the [exact minimum away from integers](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L62), the [same minimum for one extra tile](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L83) and [the unique maximizing list](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L100). |
| Signed tile and packing estimates | Lean proves the [explicit margin](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L60) of Section 7 for $0<\varepsilon\le1/200$ and $\alpha\le1/100$ under the stated centre conditions. The [summed estimates](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L116) use the weak sign for the remaining placements, with $\varepsilon,\alpha\le10^{-12}$. [Proof guide](../docs/wasted-space.md#the-explicit-tile-margin) |
| Finite examples | The [finite checks](../verification/external/orientations/README.md) test selected blocks and signed margins. No Lean result depends on them. |

[Run the checks](../docs/verification.md#orientations-and-tilt) · [Lean library](../docs/lean.md) · [Unrestricted waste estimates](../docs/wasted-space.md)
