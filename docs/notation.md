# Notation and terminology

[All results](../README.md#results) · [Lean library](lean.md) · [Notation in the papers](#notation-in-the-papers)

In the table below, **a numeric subscript gives the dimension** and **a parenthesized superscript limits the number of orientations**. The [rectangle thresholds](#rectangle-deficiency) use $x$ for the width direction and $\mathrm{rect}$ when either side may shrink.

For example, [eight unit cubes](finite-cube-packing.md#results-by-count) fill a cube of side two, so $s_3(8)=2$. [Eight unit squares](finite-square-packing.md#results-by-count) need side three even with unrestricted rotation. An upright grid attains it, so $s^{(3)}(8)=3$.

| Quantity | Unit squares | Unit $d$-cubes | Unit squares with at most $j$ orientations |
| --- | --- | --- | --- |
| Least side for $n$ tiles | $s(n)$ | $s_d(n)$ | $s^{(j)}(n)$ |
| Most tiles at side $x$ | $P(x)$ | $P_d(x)$ | $P^{(j)}(x)$ |
| Least waste at side $x$ | $W(x)$ | $W_d(x)$ | $W^{(j)}(x)$ |
| Fewest deletions that allow side below $k$ | $D(k)$ | $D_d(k)$ | $D^{(j)}(k)$ |
| Most deletions that still force side $k$ | $c^\ast(k)$ | $c_d^\ast(k)$ | $(c^\ast)^{(j)}(k)$ |

## The packing model

A **tile** is a closed unit square, or a unit cube in the specified dimension. Each tile can move and rotate independently. It must lie inside the container. Tiles may touch one another and the walls, but their interiors must be disjoint. In Lean, [`Packing`](../SquarePacking/Geometry/Basic.lean#L163) tests containment on the closed tiles and disjointness on their interiors.

Usually $n$ or $N$ counts tiles, $x$ or $L$ is a nonnegative real side length, and $k$ is a positive integer grid side. In the unrestricted plane, $s_2=s$, $P_2=P$, $W_2=W$, $D_2=D$ and $c_2^\ast=c^\ast$.

## Counts, sides and waste

A packing of $n$ tiles in an $a\times b$ rectangle has [waste](../SquarePacking/Geometry/Basic.lean#L179) $E=ab-n$, the area it leaves uncovered. The largest feasible count $P(a,b)$ gives the minimum waste $W(a,b)=ab-P(a,b)$. For a square, write $P(x)=P(x,x)$ and $W(x)=W(x,x)$.

```math
s(n)\le x\quad\Longleftrightarrow\quad n\le P(x),
\qquad W(x)=x^2-P(x).
```

For example, $P(k)=k^2$ and $W(k)=0$. The [first extra square](adding-squares.md#the-first-extra-square) fits when the side reaches $k+\delta_k$, where $\delta_k=s(k^2+1)-k$.

For [two-sided rectangle waste](wasted-space.md#two-sided-rectangle-waste), $\nu(a,b)$ is the [largest count](../SquarePacking/Deficiency/StrictRectangle.lean#L32) that fits with width strictly below $a$ and height strictly below $b$. In particular $\nu(k,k)=P(k^-)$ for positive integers. The [left fractional part](../SquarePacking/WastedSpace/TwoSided.lean#L26) $\Delta(t)=t+1-\lceil t\rceil$ equals the usual fractional part between integers and equals one at an integer.

[`minimumSide`](../SquarePacking/Deficiency/Basic.lean#L77) · [Attainment](../SquarePacking/Deficiency/Basic.lean#L125) · [`packingNumber`](../SquarePacking/Geometry/Basic.lean#L236) · [`minimumWaste`](../SquarePacking/Geometry/Basic.lean#L255) · [`minimumRectWaste`](../SquarePacking/WastedSpace/UniformWaste.lean#L59)

## Grid deficiency

**Strict compression** means fitting the remaining tiles in a square of some side $x<k$. All tiles may be rearranged. The largest count that fits strictly below $k$ is $P(k^-)$, the left limit of $P$ at $k$. Thus the [first successful deletion count](grid-deficiency.md#the-jump-in-wasted-space) is

```math
D(k)=k^2-P(k^-)=c^\ast(k)+1=\lim_{x\uparrow k}W(x).
```

At side three, $P(3)=9$. [Five squares fit below three and six require three](grid-deficiency.md). Thus $P(3^-)=5$, $D(3)=4$ and $c^\ast(3)=3$.

For a fixed number $d$ of deletions, [$K(d)$](grid-deficiency.md#fixed-deletion-thresholds) is the least positive integer $K$ with $K^2>d$ such that $s(k^2-d)=k$ for **every** integer $k\ge K$. Thus $K(0)=1$. Write $c_{\min}(k)=\min_{n\ge k}c^\ast(n)$ for the minimum on the tail. For $k\ge1$ the [inverse law](grid-deficiency.md#the-last-failure) is $K(d)\le k\iff d\le c_{\min}(k)$, even if $c^\ast$ sometimes decreases.

[`strictPackingNumber`](../SquarePacking/Deficiency/Basic.lean#L152) · [`packingDeficiency`](../SquarePacking/Deficiency/Basic.lean#L158) · [`cStar`](../SquarePacking/Deficiency/Basic.lean#L162) · [Difference of one](../SquarePacking/Deficiency/Basic.lean#L189) · [Left limit of waste](../SquarePacking/Deficiency/Basic.lean#L226)

### Rectangle deficiency

Start with a positive integer $a\times b$ grid and allow the remaining squares to move and rotate. Write $x,y$ for the new width and height. The [deletion cost](grid-deficiency.md#rectangle-deficiency) depends on which inequalities must be strict.

| Goal | Allowed dimensions | Fewest deletions | At $a=b=k$ |
| --- | --- | --- | --- |
| [Shorten the width](../SquarePacking/Deficiency/Compression.lean#L41) | $x<a$, $y\le b$ | $D_x(a,b)$ | $d(k)$ |
| [Shorten either side](../SquarePacking/Deficiency/Rectangle/Basic.lean#L105) | $x\le a$, $y\le b$, with at least one strict | $D_{\mathrm{rect}}(a,b)$ | $d(k)$ |
| [Shorten both sides](wasted-space.md#two-sided-rectangle-waste) | $x<a$, $y<b$ | $ab-\nu(a,b)$ | [$D(k)$](../SquarePacking/Deficiency/StrictRectangle.lean#L70) |

Swapping axes gives the cost $D_x(b,a)$ of shortening the height. Under [Daniel’s convention](../SquarePacking/Deficiency/Rectangle/Daniel.lean#L14), $c_{\mathrm{rect}}^\ast(a,b)$ is the largest deletion count that still forces both original dimensions. Thus

```math
D_{\mathrm{rect}}(a,b)=\min\lbrace D_x(a,b),D_x(b,a)\rbrace
=c_{\mathrm{rect}}^\ast(a,b)+1.
```

In [Sharp grid deficiency in rectangles](../papers/sharp-grid-deficiency-in-rectangles.pdf), $m=\min(a,b)$ is the shorter side and $\kappa=32/18^{3/8}$ is the leading coefficient for $D_{\mathrm{rect}}(a,b)$ in units of $m^{3/8}$. On a square, $d(k)=D_x(k,k)$ allows one side to stay at $k$. [Its ratio to $D(k)$ tends to $1/2$](grid-deficiency.md#shrinking-one-side-of-a-square).

## Orientations and tilt

An **orientation** is a signed angle modulo a quarter turn. The **inclination** of a tile $Q$ is the smallest unsigned angle $\alpha_Q$ to a grid direction. An upright square has inclination zero and a diamond has inclination $\pi/4$. Tilts of $+15^\circ$ and $-15^\circ$ give two orientations but one inclination. At $45^\circ$ the two signs give the same orientation.

With at most $j$ orientations, we may choose the angles afresh for each packing. A [fixed set of angles](orientations.md#a-fixed-set-of-angles) imposes a further restriction. The same counting identities apply for $j\ge1$.

```math
W^{(j)}(x)=x^2-P^{(j)}(x),\qquad
D^{(j)}(k)=k^2-P^{(j)}(k^-)=(c^\ast)^{(j)}(k)+1.
```

Restricting the angles gives $s^{(j)}(n)\ge s(n)$ and $W^{(j)}(x)\ge W(x)$. The [orientation guide](orientations.md) explains when equality is possible.

[`orientation`](../SquarePacking/Geometry/LocalOrientation.lean#L26) · [`UnitSquare.inclination`](../SquarePacking/Geometry/AngularEnergy.lean#L44) · [`Packing.UsesAtMost`](../SquarePacking/WastedSpace/Orientations.lean#L23) · [Restricted side](../SquarePacking/WastedSpace/CompressionAngles/Interval.lean#L22) · [Restricted count](../SquarePacking/WastedSpace/Orientations.lean#L41) · [Restricted waste](../SquarePacking/WastedSpace/Orientations.lean#L46)

## Square covering

In [square covering](square-covering.md) every point of $[0,L]^2$ must belong to a closed unit square. The tiles can overlap and cross the walls. The [count and excess](../SquarePacking/SquareCovering/Basic.lean#L152) are related by $C(L)=N(L)-L^2$. The excess counts all tile area outside the target and each extra layer of coverage inside it.

| Question | Packing | Covering |
| --- | --- | --- |
| At side $L$ | Most tiles $P(L)$ | Fewest tiles $N(L)$ |
| With $n$ tiles | Least side $s(n)$ | [Greatest side](../SquarePacking/SquareCovering/Attainment.lean#L80) $S(n)$ |
| Difference in area | Waste $W(L)=L^2-P(L)$ | Excess $C(L)=N(L)-L^2$ |

Write $\Delta=\lceil L\rceil-L$, including $\Delta=0$ at integers. The [strict-enlargement count](../SquarePacking/SquareCovering/Enlargement.lean#L85) is $\Pi(k)=\min_{\epsilon>0}N(k+\epsilon)$. The jump is $\Pi(k)-k^2$. A superscript $(3)$ on any of $N,C,S,\Pi$ allows at most three orientations modulo a quarter turn, chosen for that cover.

## Covering measures

For [covering measures](covering-measures.md), the board $B_L=(0,L)^2$ is open and the test tiles are closed. The set $\Theta$ specifies the allowed orientations. The minimum mass $\tau_\Theta(L)$ giving every test mass at least one equals the supremum of finite fractional packing weights, with pointwise capacity one even on tile boundaries.

Write $S_\Theta(L)=L^2-\tau_\Theta(L)$ for the best saving. The count $m_C(N)$ asks for the fewest nonzero orientations in one list, with the upright orientation included, keeping $S_\Theta(k)\le C$ for every integer $1\le k\le N$. For $m_C^{\mathrm{real}}(N)$ the same bound must hold for every real side $0<L\le N$. Both [minimum list lengths](covering-measures.md#how-many-angles-must-a-common-list-contain) count orientations modulo a quarter turn.

For [restricted angles](covering-measures.md#restricted-angles), a scalar subscript $\varepsilon=1/q$ denotes all orientations with $\lvert\sin\theta\rvert\le\varepsilon$ in the principal quarter-turn interval. The offsets $\alpha=\lceil L\rceil-L$ and $\beta=L-\lfloor L\rfloor$ measure distance to the next and previous integer. Both vanish for integer $L$.

## Higher dimensions and piercing

In dimension $d\ge1$, [waste](../SquarePacking/HypercubePacking/Deficiency.lean#L25) uses the count [at side $L$](../SquarePacking/HypercubePacking/Deficiency.lean#L21). [Deficiency](../SquarePacking/HypercubePacking/Deficiency.lean#L33) uses the count [strictly below side $k$](../SquarePacking/HypercubePacking/Deficiency.lean#L28).

```math
W_d(L)=L^d-P_d(L),\qquad D_d(k)=k^d-P_d(k^-)=c_d^\ast(k)+1.
```

An [unavoidable set](unavoidable-sets.md#three-ways-to-count) meets every possible unit tile in $[0,L]^d$. Whether a mark on a tile boundary counts changes the answer.

| Symbol | Meaning | Lean |
| --- | --- | --- |
| $\tau_d(L)$ | Fewest marks meeting every closed tile | [`closedNumber`](../SquarePacking/Piercing/Numbers.lean#L35) |
| $\tau_d^\circ(L)$ | Fewest marks meeting every tile interior | [`interiorNumber`](../SquarePacking/Piercing/Numbers.lean#L39) |
| $\tau_d^\ast(L)$ | Infimum of total mass giving every closed tile mass at least one | [`fractionalNumber`](../SquarePacking/Piercing/Fractional.lean#L25) |
| $\rho_d$ | Common limit of the first two counts divided by $L^d$ as $L$ grows | [`density`](../SquarePacking/Piercing/Density/Bounds.lean#L25) · [Limits](../SquarePacking/Piercing/Density/Limits.lean#L38) |

## Asymptotic notation

For nonnegative quantities, $f\lesssim g$ or $f=O(g)$ means $f\le Cg$ for a fixed constant $C>0$ in the stated range. The reverse bound is $f\gtrsim g$ or $f=\Omega(g)$. Both together give $f\asymp g$ or $f=\Theta(g)$. A subscript such as $\lesssim_\delta$ allows the constant to depend on $\delta$.

When $g$ is eventually positive, $f\sim g$ means $f/g\to1$ and $f=o(g)$ means $f/g\to0$.

In waste estimates, $\lVert x\rVert$ for a real number is the distance to the nearest integer. For vectors, $\lVert v\rVert$ denotes the Euclidean norm.

## Notation in the papers

The [papers with local LaTeX sources](../papers/README.md) use the same conventions as these guides.

- **Two orientations.** [Noninteger optima](../papers/three-orientations-are-necessary-at-large-noninteger-optima.pdf) studies when $s^{(2)}(n)=s(n)$. In [Tilted rows](../papers/tilted-rows-above-a-square-grid.pdf), $G^{(2)}(k)$ counts the extra tiles that fit strictly below side $k+3/5$ with the same limit on orientations.
- **Two dimensions.** The [hypercube paper](../papers/from-square-packing-to-hypercube-packing.pdf) uses $P_2(k)$ for the planar count at side $k$. The [cube transfer](../papers/from-square-packing-to-cube-packing.pdf) uses $P_2(k^-)$ for the count strictly below it. For example, $P_2(3)=9$ and $P_2(3^-)=5$.
