# Related problems in square packing

[All results](../README.md#results) · [Packing unit squares](square-packing.md) · [Proof guide](../docs/wasted-space.md) · [Verification](../docs/verification.md)

How much waste does a sloping wall force? Can two tile orientations already beat the ordinary grid? Can an efficient packing survive a change in the size of the container?

This page collects **working arguments under review**. The tables state the proposed bounds and identify additional hypotheses. The [Lean results](#lean-coverage) cover some ingredients. The applications on this page remain unformalized.

All tiles are unit squares with disjoint interiors. Write $E$ for the uncovered area of a given packing. The symbols $\lesssim$ and $\gtrsim$ allow constant factors, and $\asymp$ means both bounds hold. Subscripts indicate dependence on fixed parameters.

## A slanted wall

Consider a right trapezoid whose width grows from $b$ at the bottom to $B=b+\sigma h$ at the top. Write $\Delta=B-b$ and let $W_T$ be the minimum waste. The case $b=0$ gives a right triangle.

```math
T=\left\{(x,y)\ \middle|\ 0\le y\le h,\quad 0\le x\le b+\sigma y\right\},
\qquad h>0,\quad b\ge0,\quad \sigma>0.
```

| Geometry | Proposed lower bound |
| --- | --- |
| Sufficiently small slope $\sigma$ and $\Delta$ above an absolute threshold | $W_T\gtrsim h\sqrt{\sigma}=\sqrt{h\Delta}$, uniformly in $b$. |
| Sufficiently small $\sigma$ and $\Delta\ge2$ | $W_T\gtrsim h/\sqrt{B+1}$. |
| Height with $\operatorname{dist}(h,\mathbb Z)\ge r_0>0$ | $W_T\gtrsim_{r_0} b/\sqrt{h+1}$, with no lower cutoff on $\Delta$. |
| Triangle with all inclinations at most $\gamma_\ast$ in magnitude | $E\gtrsim H$ if $H\ge2$ and $\sigma H\ge2$, where $H=\min(h,c/(\sigma\gamma_\ast))$ for a small absolute $c>0$. Take $H=h$ at zero inclination. |

The first bound addresses the slope question in [Bui’s paper, §6](https://arxiv.org/abs/2508.04603v2). When $\Delta\asymp h^{1-\gamma}$ for fixed $0<\gamma<1$, it predicts a lower bound of order $h^{1-\gamma/2}$. In particular a wall that moves horizontally by $\sqrt h$ would force waste of order at least $h^{3/4}$.

The proposed argument joins two copies of the trapezoid along the sloping wall. On this seam the horizontal grid phase is $e^{2\pi i(b+\sigma y)}$. Its oscillation limits how closely a phase transported from the opposite wall can agree with it. The key estimates concern trajectories stopped before reaching the seam and the variation of the transported phase along it.

For the triangle there is a separate argument. At height $y$, at most $\lfloor\sigma y\rfloor$ horizontal chords can have length at least one. The fractional part of the width contributes at least $H/4$ after integration up to height $H$. The short chords and the excess lengths of long chords account for at most $O(\gamma_\ast\sigma H^2)$, leaving a positive fraction uncovered.

### Where the constructions match

| Range | Proposed order | Construction used |
| --- | --- | --- |
| Small $\sigma$, $\Delta\ge2$, $\sigma B^2=O(1)$ | $h/\sqrt{B+1}$ | A staircase of rectangular slabs with tilted stacks. |
| Small $\sigma$, $\Delta\ge2$, $\sigma B^{7/4}=O(1)$ | $h/\sqrt{B+1}$ | Requires the improved rectangular end estimate below. |
| $\sigma\asymp h^{-\gamma}$, fixed $0<\gamma\le1/2$, $b\gtrsim h^{1-\gamma/2}$ and $\operatorname{dist}(h,\mathbb Z)\ge r_0>0$ | $h^{1-\gamma/2}+b/\sqrt h$ | [Bui’s trapezoid construction](https://arxiv.org/abs/2508.04603v2) and the improved rectangular estimate. |

The improved estimate used here is $W(w,L)\lesssim L/\sqrt w+w^{3/4}$ for large $w$ and $L\ge Cw^{3/4}$. Its use in the last two rows depends on the cited construction and its range of aspect ratios. The constants in the table can depend on the comparison constants in the hypotheses.

The height condition matters. If $h$ is an integer, adding any integer number of full columns to the left costs no waste. Thus $W_T(h,b+n,\sigma)\le W_T(h,b,\sigma)$ for integers $n\ge0$. A penalty growing with $b$ cannot hold uniformly in the height.

## Two orientations

Count directions modulo a quarter turn. The number of available orientations and their distance from alignment impose different constraints.

| Allowed orientations | Proposed result |
| --- | --- |
| The grid and one tilt chosen for the side $x$ | Every sufficiently large square of side $x$ admits waste $O(x^{2/3})$ with a tilt of order $x^{-1/3}$. |
| Every nonzero inclination has magnitude at least $\theta_0>0$ | At $x=k+r$ with $k$ an integer and $0<r<1$, every packing satisfies $E\ge r\theta_0 x/(\theta_0+Cr)$ for an absolute $C$. |

For the construction, put an integer grid of side $\lfloor x-x^{2/3}\rfloor$ in one corner. Two bands of common width $h\asymp x^{2/3}$ remain. Choose $n=\lfloor h\rfloor+2$ and solve $n\cos\theta+\sin\theta=h$. Pack parallel stacks of $n$ squares at this tilt in the first band, then turn the stacks through a quarter turn for the second. The gaps cost $O(x/\sqrt h)$ and filling the ends with grid cells costs $O(h)$.

For the second bound, a local inclination estimate limits the total length of the set of heights meeting tilted tiles to $CE/\theta_0$. Almost every other horizontal line has an integer covered length and loses at least $r$. For fixed $r$ and $\theta_0$ this forces linear waste. The optimal exponent with two freely chosen orientations remains undetermined here.

A separate count of the five stack angles in [McClenagan’s construction](https://arxiv.org/abs/2602.01484), their reflections and the grid suggests that eleven orientations may suffice for $O(x^{3/5})$ waste. This reading still requires checking the fillings at the ends of the stacks.

## Extending a compressed packing

For positive integers $k,a,b$, let $D(k)=c^\ast(k)+1$ be the fewest deletions that permit a smaller square. Let $D_x(a,b)$ be the corresponding cost of making an $a\times b$ grid strictly narrower at fixed height $b$.

| Setting | Proposed result |
| --- | --- |
| Adding a border of integer width $t\ge1$ | $D(k+t)\le D(k)+D_x(k,t)+D_x(k+t,t)$. For $k\ge t$ the increase is at most $2D_x(k,t)\le2D(t)$. |
| All $k,t\ge1$ | $D(k+t)-D(k)\lesssim t^{2/5}$ using the staircase bound, or $\lesssim t^{3/8}$ using [Ryu’s sharper upper bound](https://doi.org/10.5281/zenodo.23278927). |
| Keeping a unit-width frame unchanged | For $L=k-\varepsilon$, $0<\varepsilon<1$, the capacity of $[0,L+1]^2\setminus[0,L)^2$ is exactly $2k-1$ unit squares. |
| Long steps, with the finite estimates below | $D(k+t)\le D(k)+t$ for $k\ge1$ and $t\ge36$. |
| The envelope $F(k)=\min_{1\le j\le k}(D(j)+k-j)$ under the same estimates | $F(k+1)\le F(k)+1$ and $0\le D(k)-F(k)\le35$. |

Choose a common compression margin $\varepsilon>0$ for the original square and two border rectangles. The right strip has dimensions $t\times(k-\varepsilon)$ and the top strip has dimensions $(k+t-\varepsilon)\times t$. Their counts give the first inequality. Adding a full column shows that $D_x(a,t)$ is nonincreasing in $a$.

The long-step argument uses tilted stacks to give

```math
D_x(n,t)\le3n-2\lfloor(n-1)/2\rfloor
\quad\text{for integers } n\ge8,\quad
4\le t<\frac{n^2+1}{2}+5-\frac4{n^2+1}.
```

For short initial grids it uses the [Square Packing Atlas](https://evand.github.io/square-packing/k2c/) estimate $D(j)\le4\lceil\sqrt{2j-7}\rceil$ for $j\ge7$, together with $D(7),D(8)\ge2$. The latter also follow from the [one-deletion theorem](square-packing.md#minimum-side-lengths-from-the-strip-measure). These bounds on increases leave both monotonicity and the upper bound of one per single step unsettled.

## Covering measures

Let $\mu$ be a finite nonnegative measure giving mass at least one to each **closed** unit square contained in $[0,k]^2$. Its saving is $A=k^2-\mu([0,k]^2)$. A packing at a strictly smaller side can be dilated slightly, then each enlarged tile replaced by its concentric unit square. The resulting closed tiles are disjoint, so $D(k)\ge\lceil A\rceil$ even when $\mu$ has atoms.

For integers $k\ge2$, let $V$ and $H$ be the unions of the interior vertical and horizontal integer grid lines, respectively.

| Constraint | Proposed consequence |
| --- | --- |
| Mass on the grid lines | $A\le(\mu(V)+\mu(H))/(k-1)+\mu(V\cap H)/(k-1)^2$. Thus $\mu(V\cup H)\ge (k-1)^2 A/(2k-1)$. |
| An interior cross $S$ formed by the two open strips $i<x<i+1$ or $j<y<j+1$, with $1\le i,j\le k-2$ integral | $\operatorname{area}(S)-\mu(S)\ge A$. |
| Changes to area measure confined to a boundary band of width $R$, with uniformly bounded mass on every unit grid edge including its endpoints | The saving is at most $O(R+1)$. |
| Certificates on every $(k+r)\times(k+s)$ rectangle of mass $m_0+rv+sh+rs p$, for independent nonnegative integers $r,s$ | If savings stay nonnegative along arbitrarily large extensions with $r=s$, then $p=1$, $v=h=k$ and the saving is constant. |

To obtain the grid-line inequality, omit one unit interval from each coordinate axis and separate the remaining intervals by small gaps. The products give $(k-1)^2$ disjoint closed squares. As the gaps shrink, the limiting closed product still has mass at least $(k-1)^2$. Averaging over the two omitted intervals counts interior grid points more often, yielding the correction terms above.

The last row uses $D(j)=o(j)$. Square extensions force $p=1$. Filling rectangles of dimensions $uL\times wL$ with $uw$ compressed square packings for fixed positive integers $u,w$ gives the separate inequalities $v,h\ge k$. Nonnegative savings along the diagonal force equality.

[Strip measure](square-packing.md#minimum-side-lengths-from-the-strip-measure) · [Unavoidable point sets](unavoidable-sets.md)

## Repairing a rotated lattice

A lattice rotated through $\arctan(1/k)$ admits a periodic tiling with $k^2+1$ tiles on a square torus of side $\sqrt{k^2+1}$. In an ordinary square some tiles cross the boundary. How much of that pattern can survive a repair?

For a packing at side $k+\delta$, $0\le\delta\le1/2$, let $N_{\rm ret}$ count the squares retained from one translate of that tilted lattice.

| Assumption | Proposed conclusion |
| --- | --- |
| Stopped-flow estimates on transverse sections | $N_{\rm ret}\lesssim k^{3/2}(E+1)$. |
| The same estimates and quantitative angular rigidity | $N_{\rm ret}\lesssim k^{3/2}(E+1)^{5/6}$. Retaining a fixed positive proportion of the grid would cost $\gtrsim k^{3/5}$ waste. |
| Stopped-flow estimates and retention of every lattice tile contained in $[w,k+\delta-w]^2$, $0\le w\le k/4$ | $E\gtrsim k/\sqrt{w+1}$ for large $k$. |
| Phase estimates in both directions and angular rigidity, with at least $k^2+1$ tiles and $\delta=o(k^{-2/5})$ | For every fixed tolerance $\eta>0$, all but $o(k^2)$ centers are within $\eta$ in the maximum norm of $(\mathbb Z+1/2)^2$. |

The inclination is only of order $1/k$, yet the vertical grid phase changes by order one across a width comparable to $k$. A narrow border leaves little distance to correct this mismatch. The final row concerns arbitrary packings, even when no part of the tilted lattice is retained.

## Lean coverage

The [planar library](square-packing.md#lean-coverage) includes the small-angle bound, phase estimates for rectangles, a staircase upper bound and the one-deletion theorem. The [finite weighted point theorem](../SquarePacking/Piercing/Finite.lean) supplies a related counting argument for discrete measures. The sloping seam, lattice repair, orientation constraints, extension inequalities and general measure arguments above require separate proofs.
