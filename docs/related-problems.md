# Related problems in square packing

[All results](../README.md#results) · [Notation](notation.md) · [Packing unit squares](square-packing.md) · [Wasted space](wasted-space.md) · [Verification](verification.md)

How much waste does a sloping wall force? Can an efficient packing survive a change in the size of the container?

The [interval bounds](#twelve-steps-and-the-envelope) have Lean proofs with external geometry and packing checks. Tables marked “proposed” describe working arguments under review. See [Lean coverage](#lean-coverage) for the other verified ingredients.

All tiles are unit squares with disjoint interiors. Write $E$ for the uncovered area of a given packing. The symbols $\lesssim$ and $\gtrsim$ allow constant factors, and $\asymp$ means both bounds hold. Subscripts indicate dependence on fixed parameters.

## A slanted wall

Consider a right trapezoid whose width grows from $b$ at the bottom to $B=b+\sigma h$ at the top. Write $\Delta=B-b$ and let $W_T$ be the minimum waste. The case $b=0$ gives a right triangle.

```math
T=\left\lbrace(x,y)\;\middle|\;0\le y\le h,\quad 0\le x\le b+\sigma y\right\rbrace,
\qquad h>0,\quad b\ge0,\quad \sigma>0.
```

| Geometry | Proposed lower bound |
| --- | --- |
| Sufficiently small slope $\sigma$ and $\Delta$ above an absolute threshold | $W_T\gtrsim h\sqrt{\sigma}=\sqrt{h\Delta}$, uniformly in $b$. |
| Sufficiently small $\sigma$ and $\Delta\ge2$ | $W_T\gtrsim h/\sqrt{B+1}$. |
| Height with $\mathrm{dist}(h,\mathbb Z)\ge r_0>0$ | $W_T\gtrsim_{r_0} b/\sqrt{h+1}$, with no lower cutoff on $\Delta$. |
| Triangle with all inclinations at most $\gamma_\ast$ in magnitude | $E\gtrsim H$ if $H\ge2$ and $\sigma H\ge2$, where $H=\min(h,c/(\sigma\gamma_\ast))$ for a small absolute $c>0$. Take $H=h$ at zero inclination. |

The first bound addresses the slope question in [Bui’s paper, §6](https://arxiv.org/abs/2508.04603v2). When $\Delta\asymp h^{1-\gamma}$ for fixed $0<\gamma<1$, it predicts a lower bound of order $h^{1-\gamma/2}$. In particular a wall that moves horizontally by $\sqrt h$ would force waste of order at least $h^{3/4}$.

The proposed argument joins two copies of the trapezoid along the sloping wall. On this seam the horizontal grid phase is $e^{2\pi i(b+\sigma y)}$. Its oscillation limits how closely a phase transported from the opposite wall can agree with it. The key estimates concern trajectories stopped before reaching the seam and the variation of the transported phase along it.

For the triangle there is a separate argument. At height $y$, at most $\lfloor\sigma y\rfloor$ horizontal chords can have length at least one. The fractional part of the width contributes at least $H/4$ after integration up to height $H$. The short chords and the excess lengths of long chords account for at most $O(\gamma_\ast\sigma H^2)$, leaving a positive fraction uncovered.

### Where the constructions match

| Range | Proposed order | Construction used |
| --- | --- | --- |
| Small $\sigma$, $\Delta\ge2$, $\sigma B^2=O(1)$ | $h/\sqrt{B+1}$ | A staircase of rectangular slabs with tilted stacks. |
| Small $\sigma$, $\Delta\ge2$, $\sigma B^{7/4}=O(1)$ | $h/\sqrt{B+1}$ | Requires the improved rectangular end estimate below. |
| $\sigma\asymp h^{-\gamma}$, fixed $0<\gamma\le1/2$, $b\gtrsim h^{1-\gamma/2}$ and $\mathrm{dist}(h,\mathbb Z)\ge r_0>0$ | $h^{1-\gamma/2}+b/\sqrt h$ | [Bui’s trapezoid construction](https://arxiv.org/abs/2508.04603v2) and the improved rectangular estimate. |

The improved estimate used here is $W(w,L)\lesssim L/\sqrt w+w^{3/4}$ for large $w$ and $L\ge Cw^{3/4}$. Its use in the last two rows depends on the cited construction and its range of aspect ratios. The constants in the table can depend on the comparison constants in the hypotheses.

The height condition matters. If $h$ is an integer, adding any integer number of full columns to the left costs no waste. Thus $W_T(h,b+n,\sigma)\le W_T(h,b,\sigma)$ for integers $n\ge0$. A penalty growing with $b$ cannot hold uniformly in the height.

## Two orientations

The [orientations and tilt results](orientations.md) develop the grid-and-bands construction and give a matching two-orientation lower bound at sides a fixed distance from the integers. They also treat [strict compression](orientations.md#two-orientations-near-integers) and [the number of tiles at each inclination](orientations.md#how-many-tiles-must-turn).

## Extending a compressed packing

For positive integers $k,a,b$, let $D(k)=c^\ast(k)+1$ be the fewest deletions that permit a smaller square. Let $D_x(a,b)$ be the corresponding cost of making an $a\times b$ grid strictly narrower at fixed height $b$.

| Setting | Proposed result |
| --- | --- |
| Adding a border of integer width $t\ge1$ | $D(k+t)\le D(k)+D_x(k,t)+D_x(k+t,t)$. For $k\ge t$ the increase is at most $2D_x(k,t)\le2D(t)$. |
| All $k,t\ge1$ | $D(k+t)-D(k)\lesssim t^{2/5}$ using the staircase bound, or $\lesssim t^{3/8}$ using [Ryu’s sharper upper bound](https://doi.org/10.5281/zenodo.23278927). |
| Keeping a unit-width frame unchanged | For $L=k-\varepsilon$, $0<\varepsilon<1$, the capacity of $[0,L+1]^2\setminus[0,L)^2$ is exactly $2k-1$ unit squares. |

Choose a common compression margin $\varepsilon>0$ for the original square and two border rectangles. The right strip has dimensions $t\times(k-\varepsilon)$ and the top strip has dimensions $(k+t-\varepsilon)\times t$. Their counts give the first inequality. Adding a full column shows that $D_x(a,t)$ is nonincreasing in $a$.

### Twelve steps and the envelope

The [reusable corner construction](grid-deficiency.md#twelve-steps-and-a-reusable-corner) gives a bound for every starting index. Write $F(j)=\min_{1\le i\le j}(D(i)+j-i)$. For integers $k,r\ge1$,

```math
D(k+r)-D(k)\le F(r+1)
=r+1-\max_{1\le t\le r+1}\bigl(t-D(t)\bigr).
```

| Setting | Verified result |
| --- | --- |
| Long steps | The increase is at most $r$ for $r\ge12$, $r-1$ for $r\ge17$, $r-2$ for $r\ge20$ and $r-3$ for $r\ge22$. |
| Envelope | $F(k+1)=\min\lbrace D(k+1),F(k)+1\rbrace$ and $0\le D(k)-F(k)\le1$, with the upper gap attained at $k=2$. |

The first step from side one to side two increases $D$ by two. For later steps, see the [questions about monotonicity and one-step increases](grid-deficiency.md#open-questions).

[Paper](../papers/twelve-steps-and-a-reusable-corner.pdf) · [Lean proof](../SquarePacking/Deficiency/Steps/Envelope.lean) · [Geometric inequalities and four packings](../verification/external/steps/README.md)

## Covering measures

The [fractional packing theorem and finite-list bounds](covering-measures.md) use closed tiles strictly inside the board. The questions below also test tiles that touch the walls. The [absolute bound on savings](covering-measures.md#bounded-savings) still applies because restricting any cover to the open board preserves all interior tests. It gives no numerical bound for a particular side.

Let $\mu$ be a finite nonnegative measure giving mass at least one to each **closed** unit square contained in $[0,k]^2$. Its saving is $A=k^2-\mu([0,k]^2)$. A packing at a strictly smaller side can be dilated slightly, then each enlarged tile replaced by its concentric unit square. The resulting closed tiles are disjoint, so $D(k)\ge\lceil A\rceil$ even when $\mu$ has atoms.

For integers $k\ge2$, let $V$ and $H$ be the unions of the interior vertical and horizontal integer grid lines, respectively.

| Constraint | Proposed consequence |
| --- | --- |
| Mass on the grid lines | $A\le(\mu(V)+\mu(H))/(k-1)+\mu(V\cap H)/(k-1)^2$. Thus $\mu(V\cup H)\ge (k-1)^2 A/(2k-1)$. |
| An interior cross $S$ formed by the two open strips $i<x<i+1$ or $j<y<j+1$, with $1\le i,j\le k-2$ integral | $\mathrm{area}(S)-\mu(S)\ge A$. |
| Changes to area measure confined to a boundary band of width $R$, with uniformly bounded mass on every unit grid edge including its endpoints | The proposed $O(R+1)$ bound follows from the [uniform ceiling](covering-measures.md#bounded-savings), which is independent of $R$ and the edge masses. |
| Certificates on every $(k+r)\times(k+s)$ rectangle of mass $m_0+rv+sh+rs p$, for independent nonnegative integers $r,s$ | If savings stay nonnegative along arbitrarily large extensions with $r=s$, then $p=1$, $v=h=k$ and the saving is constant. |

To obtain the grid-line inequality, omit one unit interval from each coordinate axis and separate the remaining intervals by small gaps. The products give $(k-1)^2$ disjoint closed squares. As the gaps shrink, the limiting closed product still has mass at least $(k-1)^2$. Averaging over the two omitted intervals counts interior grid points more often, yielding the correction terms above.

The last row uses $D(j)=o(j)$. Square extensions force $p=1$. Filling rectangles of dimensions $uL\times wL$ with $uw$ compressed square packings for fixed positive integers $u,w$ gives the separate inequalities $v,h\ge k$. Nonnegative savings along the diagonal force equality.

[Strip measure](square-packing.md#minimum-side-lengths-from-the-strip-measure) · [Unavoidable point sets](unavoidable-sets.md)

## Repairing a rotated lattice

A lattice rotated through $\arctan(1/k)$ admits a periodic tiling with $k^2+1$ tiles on a square torus of side $\sqrt{k^2+1}$. In an ordinary square some tiles cross the boundary. How much of that pattern can survive a repair?

For a packing at side $k+\delta$, $0\le\delta\le1/2$, let $N_{\mathrm{ret}}$ count the squares retained from one translate of that tilted lattice.

| Assumption | Proposed conclusion |
| --- | --- |
| Stopped-flow estimates on transverse sections | $N_{\mathrm{ret}}\lesssim k^{3/2}(E+1)$. |
| The same estimates and quantitative angular rigidity | $N_{\mathrm{ret}}\lesssim k^{3/2}(E+1)^{5/6}$. Retaining a fixed positive proportion of the grid would cost $\gtrsim k^{3/5}$ waste. |
| Stopped-flow estimates and retention of every lattice tile contained in $[w,k+\delta-w]^2$, $0\le w\le k/4$ | $E\gtrsim k/\sqrt{w+1}$ for large $k$. |
| Phase estimates in both directions and angular rigidity, with at least $k^2+1$ tiles and $\delta=o(k^{-2/5})$ | For every fixed tolerance $\eta>0$, all but $o(k^2)$ centers are within $\eta$ in the maximum norm of $(\mathbb Z+1/2)^2$. |

The inclination is only of order $1/k$, yet the vertical grid phase changes by order one across a width comparable to $k$. A narrow border leaves little distance to correct this mismatch. The final row concerns arbitrary packings, even when no part of the tilted lattice is retained.

## Lean coverage

The [planar library](square-packing.md#lean-coverage) includes the small-angle bound, phase estimates for rectangles, a staircase upper bound and the one-deletion theorem. The [finite weighted point theorem](../SquarePacking/Piercing/Finite.lean) supplies a related counting argument for discrete measures. The [interval proof](../SquarePacking/Deficiency/Steps/Envelope.lean) uses [exact checks](../verification/external/steps/README.md) of the corner, column and finite layouts. The sloping seam, lattice repair, rectangular border estimates and general measure arguments above require separate proofs.
