# Why half-integer squares waste area

[Planar results](../results/square-packing.md) · [Paper](../papers/the-cost-of-half-a-unit-in-square-packing.pdf) · [Lean statements](../results/square-packing.md#lean-coverage)

A $k$-by-$k$ grid of unit squares leaves $k+\tfrac14$ units of area uncovered when its container grows to side $k+\tfrac12$. How much can we recover by moving and tilting the squares? Write $W(x)$ for the least possible uncovered area at side $x$. The phase lower bound and the three-orientation construction together give

```math
W(k+\tfrac12)=\Theta(k^{3/5}).
```

Roth and Vaughan proved a lower bound of order $k^{1/2}$ on this sequence. Chung and Graham’s Challenge 3 asked whether the exponent could exceed $1/2$ by a fixed amount. Here the gain is $1/10$. Bui and McClenagan established the matching upper bound. Lean proves it here with a [three-orientation packing](../SquarePacking/WastedSpace/Orientations.lean#L125). [Half-integer theorem in Lean](../SquarePacking/WastedSpace.lean#L81) · [Roth and Vaughan](https://doi.org/10.1016/0097-3165(78)90005-5) · [Chung and Graham, §5](https://fanchung.ucsd.edu/wp/spacking.pdf#page=12) · [Bui](https://arxiv.org/abs/2508.04603v2) · [McClenagan](https://arxiv.org/abs/2602.01484)

## Counting tilted tiles

The same phase estimates also constrain how the waste is achieved. Let $T_+$ count nonupright tiles and put $`p=L\,\mathrm{dist}(L,\mathbb Z)`$. At a small cutoff $t$ the angular energy below $t$ is at most $t^2T_+$. The boundary estimate therefore gives $p\lesssim E/t+t^2T_+$. For $p>0$, choose $t$ a sufficiently small constant times $\sqrt{p/(p+T_+)}$ and absorb the second term. The resulting [Lean theorem](../SquarePacking/WastedSpace/TiltCounts.lean#L101) gives $p^3\lesssim E^2(p+T_+)$, also valid at $p=0$. At half-integer sides, waste $O(L^{3/5})$ forces at least order $L^{9/5}$ nonupright tiles.

In the other direction, each tile with inclination in $[x,2x)$ contributes at least $x^2$ to the energy below $2x$. Summing the bounds on successive intervals gives the [upper tail in Lean](../SquarePacking/WastedSpace/TiltCounts.lean#L168). The [orientations page](../results/orientations.md#how-many-tiles-must-turn) lists the sharper counts in specific intervals.

## Two inclination intervals

Suppose $E\le C L^{3/5}$ and $\mathrm{dist}(L,\mathbb Z)\ge\delta>0$. To locate the inclinations of the tilted tiles, the Lean proof uses [separate cutoffs](../SquarePacking/Fourier/DiagonalEstimate.lean#L57) for how tiles steer a transport path and how fast the phase changes along it.

Write $N(l,h)$ for the [number of tiles](../SquarePacking/Transport/BandPrediction.lean#L30) with inclination in $(l,h]$. A path surviving the velocity cutoff $Kv$ only meets inclinations at most $Kv$. Saturating the phase rate at $Kt\le Kv$ adds an [error](../SquarePacking/Transport/BandPrediction.lean#L105) bounded by a constant times $(Kv)^2$ per unit of time on tiles in $(Kt,Kv]$. A second interval appears when we test the phase prediction up to inclination $d$ and charge the remaining tiles up to $2\Lambda$ their full error. For $0<\Lambda\le t\le v$ sufficiently small, the [boundary estimate](../SquarePacking/WastedSpace/TiltScales/Bands.lean#L195) gives

```math
\begin{aligned}
L\,\mathrm{dist}(L,\mathbb Z)
&\lesssim 1+E/\Lambda+(t+v^2+d/v)E^2\\
&\quad + dE(Kv)^2 N(Kt,Kv) + (2\Lambda)^2 N(d,2\Lambda).
\end{aligned}
```

Put $x=L^{1/5}$, $\Lambda=a/x^2$ and $t=b/x$. Choose $a$ large and $b$ small so $E/\Lambda$ and $tE^2$ take up only a small fraction of the left side. The [proof in Lean](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L183) now applies this inequality twice to the same packing.

* Take $v=t$ and $d=z/x^2$ with $z$ small. The first interval is empty and $(d/v)E^2$ is small compared with the left side. The term for the second interval must be $\gtrsim x^5$. Its coefficient is $O(x^{-4})$, forcing $\Omega(x^9)$ tiles.
* Take $d=2\Lambda$ and $v=Y/x$ with $Y$ large. The second interval is empty and $(d/v)E^2$ is again small. The coefficient of the first count is $dE(Kv)^2=O(x^{-1})$, forcing $\Omega(x^6)$ tiles.

In both applications $v^2 E^2=O(x^4)$. For sufficiently large $x$, the upper endpoint $2a/x^2$ of the smaller interval lies strictly below $Kb/x$, the lower endpoint of the larger one.

## Tilted tiles above a grid

Let $L=k+r$ with $0<r\le1/2$, $m=N-k^2$ and $E=L^2-N$. Write $Y$ for the uncovered area outside the slits, the strips where either coordinate has fractional part less than $r$. Let $X(t)$ be the sum of squared inclinations up to $t$.

**A cutoff independent of the gap.** The [grid estimate](../SquarePacking/WastedSpace/TiltScales/GridEnergy.lean#L80) holds for every $t>0$.

```math
m+Y/2\le 8r X(t)+D r E/t.
```

Use the periodic weight of mean one on each unit cell that vanishes on the slits. Multiply each tile's deficit by $1-\min(1,\alpha_Q/t)$. The [cell comparison](../SquarePacking/WastedSpace/GridThreshold/Cells.lean#L87) uses ordinary local rigidity to bound the error of this replacement by $O(rE/t)$. In particular, $t$ may be much smaller than $r$.

Suppose $E\le C L^{3/5}$. When $E\le Lr$, we have $m\ge kr\ge Lr/2$. More generally, if $m+Y/2\ge\delta Lr$, take $t=B L^{-2/5}$ with $B$ large enough that $D r E/t\le\delta Lr/2$. This gives $X(t)\ge\delta L/16$. The [same two interval tests](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L162) now give [both counts](../SquarePacking/WastedSpace/TiltScales/AboveGrid.lean#L23) without a lower bound on the distance to the nearest integer.

**Displaced tiles near the grid.** A tile is exceptional when each coordinate of its centre is more than $1/10$ from every half-integer. Use the [grid cutoff](../SquarePacking/WastedSpace/GridThreshold/Cells.lean#L250) with fixed large multiplier $K$. This gives weights $w_Q$ in $[0,1]$ supported on $\alpha_Q\le Br$ for a constant $B$ depending on $K$. Write $S$ for the weighted exceptional energy, $X_w$ for the weighted total energy and $H$ for the discarded energy. When $m\ge1$, the [signed estimate](../SquarePacking/WastedSpace/TiltScales/SignedCutoff.lean#L96) and [axial comparison](../SquarePacking/WastedSpace/TiltScales/Axial.lean#L130) give

```math
1+Y/4\le809rS,\qquad X_w\le80E+42S.
```

By the [off-slit energy estimate](../SquarePacking/WastedSpace/GridThreshold/Energy.lean#L21), $H\lesssim Y^2$. If $H\ge S$, these inequalities force $r^2 S\gtrsim1$. Otherwise the [discrete determinant bound](../SquarePacking/WastedSpace/TiltScales/Exceptional.lean#L77) gives at most $O(S(E+S))$ exceptional tiles below $Br$. To apply it, remove the tiles above $1/1000$. For $Br\le1/1000$ each removed tile costs at least $10^{-6}$ in discarded energy, so this increases the waste by $O(H)$. Each counted tile contributes at most $B^2r^2$, giving [$r^2(E+S)\gtrsim1$](../SquarePacking/WastedSpace/TiltScales/Obstruction.lean#L73) in either case.

Since $E\le 2kr$, small $kr^3$ forces $S\gtrsim r^{-2}$. Tiles of inclination at most $a/(Lr)$ contribute at most $a^2/r^2$ by area. For small fixed $a>0$ the remaining energy forces [at least order $r^{-4}$ exceptional tiles](../SquarePacking/WastedSpace/TiltScales/Obstruction.lean#L186) in $(a/(Lr),Br]$.

**Localizing the phase test.** Large tilts may carry much more energy than the retained tiles. To control their contribution, [average the weights](../SquarePacking/WastedSpace/TiltScales/Gate.lean#L66) over the completed packing to get a smooth function $\chi$. Slit stability gives $\int |\nabla\chi|+\sum_Q\int_Q|\chi-w_Q|\lesssim E+Y/(Kr)$. If $q$ is the smoothed phase speed, moving $\chi$ inside the average gives $\int\chi q\le X_w+O(E+Y/(Kr))$.

Along each trajectory, [differentiate the weighted phase deviation](../SquarePacking/WastedSpace/TiltScales/Path.lean#L89) $\chi(e^{2\pi i P}-1)$, where $P$ is the predicted phase lift. The two terms cost the variation of $\chi$ and the weighted speed. In the [two-direction test](../SquarePacking/WastedSpace/TiltScales/WeightedTest.lean#L104), each transverse derivative is paired with a weighted deviation in the other direction. Put

```math
T=E+Y/\sqrt r,\qquad M=X_w+E+Y/r,\qquad b=(4K+5000)r.
```

The test has integrated gradient $O((1+bT)M)$. On tiles of inclination at most $b$, its error relative to the weighted centre phase is at most $32b+e(p)$ with $\int e\lesssim(1+T)M$. Smoothing at radius $1/b$ costs $O((1+bT)M/b)$ in integrated error. The [tile estimate](../SquarePacking/WastedSpace/OrientationThreshold/Moment.lean#L32) multiplies these integrated errors by at most $b^2$, giving $O((b+b^2T)M)$ in all.

The [diagonal comparison](../SquarePacking/WastedSpace/TiltScales/Diagonal.lean#L66) uses a second cutoff with multiplier $2K$. It equals one wherever $w_Q$ is positive. This keeps the contribution of a displaced tile proportional to $w_Q$, even near the upper end of the taper. For total angular energy $\mathcal A=X_w+H$, the [weighted sum](../SquarePacking/WastedSpace/OrientationThreshold/Moment.lean#L136) gives

```math
S\lesssim 1+E+\frac{Y}{Kr}+b\mathcal A+(b+b^2T)M.
```

**Why the off-slit area must be large.** First choose $K$ large enough to absorb the $Y/(Kr)$ term using $Y\le3236rS$. Now suppose $r$, $kr^3$ and $r^{3/2}Y$ are all small. Since $r^2S$ is bounded below and $r^2 E\le 2kr^3$, both $1$ and $E$ are small compared with $S$. Hence $M=O(S)$ and $b^2T=O_K(r^2E+r^{3/2}Y)$ is small. The discarded energy costs at most $O_K(rY^2)$, which is small compared with $S$ because $r^3Y^2=(r^{3/2}Y)^2$. This contradicts the diagonal comparison. Thus [the original packing has $Y\gtrsim r^{-3/2}$](../SquarePacking/WastedSpace/TiltScales/OffSlit.lean#L94) whenever $m\ge1$ and $r,kr^3$ are sufficiently small.

**Both counts.** The surplus handles the case $E\le Lr$. If $Lr<E\le C L^{3/5}$, then $r<C L^{-2/5}$. For large $k$ the off-slit bound now gives $Y\gtrsim r^{-3/2}\gtrsim_C Lr$. This supplies the same grid estimate and proves [Corollary 9](../SquarePacking/WastedSpace/TiltScales/Near.lean#L63) for every $0<r\le1/2$ with $N>k^2$ and $E\le C L^{3/5}$. For [Theorem 8](../SquarePacking/WastedSpace/TiltScales/Near.lean#L114), the assumptions $N>k^2$ and $r\le C k^{-2/5}$ already give $E\le 2kr\le 2C k^{3/5}$.

## Counting the three orientations

First find a [nearly upright tile](../SquarePacking/WastedSpace/TiltScales/Separated.lean#L22). For $E\le C L^{3/5}$, only $O(L^{9/5})$ tiles have inclination at least $L^{-2/5}$ by the upper tail. The remaining $L^2-o(L^2)$ tiles have total angular energy $O(L)$ by the diagonal estimate. At least one therefore has inclination $O(L^{-1/2})$. This step works for every fractional part of $L$.

Away from integers the nearly upright tile lies [below both populated intervals](../SquarePacking/WastedSpace/TiltScales/Separated.lean#L152) for large $L$. With at most three signed orientations, each interval must then contain exactly one of them. Order the orientations by inclination $a_1<a_2<a_3$ and write $N_i$ for their counts. The interval counts give $N_2\gtrsim L^{9/5}$ and $N_3\gtrsim L^{6/5}$.

Since $a_3\asymp L^{-1/5}$, the [energy bound](../SquarePacking/WastedSpace/BoundedTilt/Energy.lean#L28) gives $\sum_i N_i a_i^2\lesssim E+a_3 E^2\lesssim L$. Dividing by $a_2^2$ and $a_3^2$ gives $N_2\lesssim L^{9/5}$ and $N_3\lesssim L^{7/5}$. Thus $L^2-N_1=N_2+N_3+E$ lies between $N_2$ and $2N_2$ for large $L$. [All three counts in Lean](../SquarePacking/WastedSpace/TiltScales/ThreeOrientations.lean#L76)

## Constructing the populations

Let $v=L^{1/5}$ and $R=v^3$. The [outer bands](../SquarePacking/WastedSpace/Staircase/Bands.lean#L218) have combined area $D$ between $v^9$ and $4v^9$. Their central stacks alone give at least $D-70v^6$ tiles at the smaller tilt. That leaves room for at most $70v^6$ tiles at the larger tilt in the bands. This area estimate avoids counting the tiles in each staircase block.

**Varying the larger population.** Choose $v^6\le Z\le v^7$. Replace a rectangle in the upright core by stacks of inclination $\gamma\asymp 1/v$ with upright ends. The width is $B=\lceil Z/R\rceil$. Rounding an arbitrary stack height up to the next integer could waste order $B$ area across the rectangle, which can exceed $R$. Instead, put $\Delta=1-\cos\gamma$, $p=\sin\gamma$ and choose

```math
d=\lfloor\Delta R\rfloor,\qquad n=\left\lceil\frac{d+p}{\Delta}\right\rceil,\qquad H=n-d.
```

The [height calculation](../SquarePacking/WastedSpace/Staircase/Replacement.lean#L77) gives $0\le H-(n\cos\gamma+p)<\Delta$. The [reflected rectangle](../SquarePacking/WastedSpace/Staircase/Replacement.lean#L133) reuses $+\gamma$, adds at least $Z/6$ tiles at that angle and loses at most $40R$ area. Its two complementary rectangles fill exactly with upright cells. This works even for $Z=v^6$.

[Lean tracks all three counts](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L28) through the assembly and through deletion of surplus tiles. For $1840R\le L^2-N\le5000R$, it constructs exactly $N$ tiles with $v^9/2\le N_2\le5v^9$ and $Z/12\le N_3\le80Z$. For $L=k+2000k^{-2/5}$ and $N=k^2+1$, the difference $L^2-N$ is asymptotic to $4000R$, so this also covers one extra tile. [Full range](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L190) · [One extra tile](../SquarePacking/WastedSpace/TiltScales/Matching.lean#L211)

**Attaining the upper tail.** For a small target $x\ge L^{-2/5}$, use a [replacement band](../SquarePacking/WastedSpace/Staircase/TailBand.lean#L119) of width comparable to $R/x$ and height comparable to $R/\sqrt{x}$. This time both ends use staircase blocks. Their cost is $O(x^{-3/2}+R)=O(R)$ since $Rx^{3/2}\ge1$. The central stacks give order $R^2x^{-3/2}$ tiles at exactly $x$. For $x\ge1/4000000$, a [rotated grid](../SquarePacking/WastedSpace/Staircase/RotatedGrid.lean#L34) in a square of side $\lceil R\rceil$ suffices. Its retained cells cover everything outside a border of width two.

The [construction for each target](../SquarePacking/WastedSpace/TiltScales/TailSharpness.lean#L92) uses at most five orientations. At $x=\gamma$ the reflected stacks reuse the old positive tilt, so [four orientations suffice](../SquarePacking/WastedSpace/TiltScales/TailSharpness.lean#L110) for order $L^{3/2}$ tiles at that inclination.

## When a fourth inclination is necessary

Write $R=L^{3/5}$ and suppose $E\le C R$. Take $L^{-2/5}\le x\le x_0$ with $x_0$ sufficiently small. Suppose the number $T(x)$ of tiles with inclination at least $x$ satisfies $T(x)\ge cR^2x^{-3/2}$. Choose $H$ large so that the [upper tail](../SquarePacking/WastedSpace/TiltCounts.lean#L168) gives $T(Hx)\le (c/2)R^2x^{-3/2}$. The tiles in $[x,Hx)$ alone contribute at least $(c/2)R^2\sqrt{x}$ to the angular energy below $Hx$. Since $R^2\sqrt{x}\ge L$, the [coarse energy bound](../SquarePacking/Geometry/RealExteriorGrid.lean#L199) of order $E^2$ ensures $E\ge1$ for large $L$, as required in the next step.

In the [energy estimate with two intervals](../SquarePacking/WastedSpace/TiltScales/Bands.lean#L150), put $\Lambda=Hx$, $d=2\Lambda$, $t=q\sqrt{x}$ and $v=V\sqrt{x}$. The second interval is empty. Since $Rx^{3/2}\ge1$, the term $E/\Lambda$ is at most $(C/H)R^2\sqrt{x}$. After choosing $H$ large, take $q$ small and $V$ large, then $x$ sufficiently small. The terms independent of the first count now account for only a fixed fraction of the energy lower bound.

The coefficient of $N(Kt,Kv)$ is $O(Rx^2)$, so [at least order $R x^{-3/2}$ tiles](../SquarePacking/WastedSpace/TiltScales/Fourth.lean#L157) have inclination comparable to $\sqrt{x}$. At $x=\beta L^{-1/5}$ for fixed $\beta>0$, this gives [at least order $L^{9/10}$ tiles](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L28) at scale $L^{-1/10}$. This scale lies above both forced intervals and the nearly upright tile. The packing therefore needs at least four orientations [away from integers](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L128) and [under the hypotheses of Corollary 9](../SquarePacking/WastedSpace/TiltScales/FourOrientations.lean#L142).

## Sharp counts at several thresholds

The [exact orientation budget](../results/orientations.md#sharp-counts-at-several-thresholds) uses one packing for a fixed finite set of exponents $\mathcal B\subset(0,2/5]$. Lean's [normalized count](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean#L34) is $cR^2\le T(x)x^{3/2}$ with $R=L^{3/5}$ and $x=L^{-\beta}$. The positive constant $c$ is common to all targets and sufficiently large sides.

**Lower bound.** At a sufficiently large fixed multiple $Kx$, the upper tail accounts for at most half of $T(x)$. Thus some tile has inclination in $[x,Kx)$. The [square-root estimate](../SquarePacking/WastedSpace/TiltScales/Tails/Forced.lean#L83) forces another at scale $\sqrt x$. [Separating the intervals](../SquarePacking/WastedSpace/TiltScales/Tails/Separate.lean#L86) for distinct exponents counts the absolute inclinations, including the nearly upright one. The lower bound applies away from integers and whenever $L=k+r$, $0<r\le1/2$, and the packing beats the upright grid.

**Reusing signed angles.** Draw $\beta\to\beta/2$ from every exponent in $\mathcal B\cup\lbrace 2/5\rbrace$. The [outer stack angle](../SquarePacking/WastedSpace/TiltScales/Tails/Outer.lean) has magnitude at least $L^{-2/5}$. Across an arrow, a signed angle $\sigma x$ prescribes $-\sigma\arccos(1-\tan x)$. The [assignment](../SquarePacking/WastedSpace/TiltScales/Tails/Angles.lean#L64) processes larger exponents first. It may link any two available levels related by halving. [Reflection and placement](../SquarePacking/WastedSpace/TiltScales/Tails/Patches.lean) give disjoint rectangles realizing those exact signs.

**Keeping the waste coefficient fixed.** Set $v=L^{1/5}$ and let $q$ be the number of targets other than $2/5$. Use $w=v/(10(q+1))$ in place of $v$ for each new rectangle. For fixed $\beta<2/5$, eventually $L^{-\beta}\ge w^{-2}$, so the rounding argument still works. Each count loses only a constant factor depending on the targets. The [construction](../SquarePacking/WastedSpace/TiltScales/Tails/Construction.lean#L21) gives

```math
E\le1800v^3+4000q w^3\le1804L^{3/5}.
```

At $L=k+Dk^{-2/5}$ with fixed $D\ge2000$, the [area surplus](../SquarePacking/WastedSpace/TiltScales/Tails/Grid.lean#L23) covers that loss. [Trimming](../SquarePacking/WastedSpace/TiltScales/Tails/Trim.lean#L43) to exactly $k^2+1$ removes at most half of every requested count for large $k$.

**Maximizing the number of targets.** Each halving path contributes one final exponent outside $\mathcal B\cup\lbrace 2/5\rbrace$. With $m$ orientations, reaching $m-2$ targets requires $2/5$ itself to be a target and all exponents to belong to one path. Lean proves [the equality case](../SquarePacking/WastedSpace/TiltScales/Tails/Budget.lean#L115) by removing the least exponent and inducting on the remaining set. [Both budget theorems and the maximum](../SquarePacking/WastedSpace/TiltScales/SimultaneousTails.lean)

The two cases in the paper’s diagram can be checked directly in Lean.

```lean
import SquarePacking.WastedSpace.TiltScales.SimultaneousTails
import Mathlib.Tactic.NormNum
open SquarePacking.WastedSpace.Tails

example : budget {1 / 3, 1 / 6} = 6 := by
  norm_num [formula, Finset.image_insert, Finset.insert_union, Finset.card_insert_of_notMem]

example : budget {1 / 3, 1 / 4} = 7 := by
  norm_num [formula, Finset.image_insert, Finset.insert_union, Finset.card_insert_of_notMem]
```

## Prescribing the limiting counts

The [profile criterion](../results/orientations.md#prescribing-the-limiting-counts) fixes the leading coefficients, including the values at exponents omitted from the positive support. For the [rational example](../SquarePacking/WastedSpace/TailProfiles/Examples.lean#L18), enumerate the rationals in $(0,2/5]$ without repetition as $b_1,b_2,\ldots$ and take $c_{b_j}=4^{-j}/10000$ for $j\ge1$. The sum of the square roots is $1/100$, small enough even for the prescribed tile count.

**Choosing the stack count.** Write $R=L^{3/5}$. The [two outer bands](../SquarePacking/WastedSpace/TailProfiles/Outer.lean) have stack inclination strictly less than $L^{-2/5}$. This matters if $c_{2/5}=0$. For each selected $b$ put $s=L^{-b/2}$ and target $Z=c_bR^2/s^3$ tiles of inclination $s^2$. The [inner rectangle](../SquarePacking/WastedSpace/TailProfiles/Patch.lean) has cost parameter

```math
u_b=R\left(2\sqrt{c_b}+\mathbf{1}_{b=2/5}(1+4c_b)\right).
```

Choose its integer height $H$ first, then take width $\lfloor Z/H\rfloor$. The waste is at most $1400u_b$ and the error in the stack count is at most $200u_b^2$. These bounds use the same rounding at the endpoint. Only the endpoint needs a reserve to ensure $u_b s^3\ge1$.

**Passing to a countable set.** Use a [growing finite list](../SquarePacking/WastedSpace/TailProfiles/Selection.lean) $F_L$ that fits the core and the orientation cap. Since the sum of the $u_b$ is $O_K(R)$, the sum of their squares is $O_K(R^2)$. Counting both the [tiles above and below a threshold](../SquarePacking/WastedSpace/TailProfiles/Count.lean) controls all the auxiliary angles, even when some coincide. This gives

```math
\frac{T(L^{-\beta})}{L^{6/5+3\beta/2}}
=\sum_{\substack{b\in F_L\\ b\le\beta}}c_b L^{-3(\beta-b)/2}
+O_K(L^{-3\beta/2}).
```

Only $b=\beta$ contributes in the limit. Since the $c_b$ are summable, [dominated convergence](../SquarePacking/WastedSpace/TailProfiles/Limit.lean) applies even at accumulation points. For $K\le1/100$ the waste is below $3900R$. At the prescribed sides the available area above $k^2+1$ is asymptotic to $2DR$. Removing the surplus tiles leaves the limits unchanged.

**Why square roots appear.** For $M\ge\max(1,E)$ and a finite set $Y$ of thresholds at least $M^{-2/3}$ with successive ratios at least two, the [separated tail bound](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L37) gives

```math
\sum_{y\in Y}y^{3/4}\sqrt{T(y)}\lesssim M.
```

Let $N_s$ count inclinations in $(s^2/4,s^2]$. For $M_0=\max(1,E)$, [Proposition 3](../papers/which-tilt-thresholds-can-be-sharp-together.pdf#page=2), [proved in Lean](../SquarePacking/WastedSpace/TailProfiles/Diagonal.lean#L28), gives

```math
s^3 N_s\lesssim M_0/s^3+M_0^2\sqrt{s}+G_sH_s.
```

The [projection cost](../SquarePacking/WastedSpace/TailProfiles/Projections.lean) $G_s$ charges $s^2$ per unit length of the projections of tiles with inclination at least $s^2/8$. The [transport cost](../SquarePacking/WastedSpace/TailProfiles/Variation.lean) $H_s$ measures the total variation of the saturated secant field divided by $s$ when $2s\le1$, and is zero otherwise. If the smoothed inclination at a point is $g>0$, the chain rule bounds its contribution by a constant times $\min(g/s,s/g)$ times the size of its gradient. The factors sum geometrically on either side of $g$.

The [path estimate](../SquarePacking/WastedSpace/TailProfiles/Paths.lean) excludes trajectories whose accumulated variation is large enough to reach a tile tilted by more than $s$. The [phase estimate](../SquarePacking/WastedSpace/TailProfiles/Prediction.lean) and the [diagonal test](../SquarePacking/WastedSpace/TailProfiles/Detector.lean) retain the product $G_sH_s$. Each cost sums to $O(E)$ over separated scales. Taking square roots before summing lets Cauchy–Schwarz bound the sum of $\sqrt{G_sH_s}$ by $O(E)$. This gives the [band sum](../SquarePacking/WastedSpace/TailProfiles/Bands.lean) and then the [bound for tails](../SquarePacking/WastedSpace/TailProfiles/Tails.lean).

Distinct fixed powers $L^{-\beta}$ eventually separate. Set $M=\max(1,C)L^{3/5}$, divide by $L^{3/5}$ and take [lower limits](../SquarePacking/WastedSpace/TailProfiles/Necessity.lean). Every finite sum of the square roots is then $O(\max(1,C))$. This works along any sequence of sides tending to infinity. Together with the [construction](../SquarePacking/WastedSpace/TailProfiles/Realize.lean) it proves the [criterion](../SquarePacking/WastedSpace/TailProfiles/Criterion.lean#L56).

## Counting the two orientations

Suppose $L$ stays a fixed positive distance from the integers and $E\le C L^{2/3}$. With at most two orientations the [tilt bounds](../SquarePacking/WastedSpace/TiltScales.lean#L98) give a least inclination $a=O(L^{-1/2})$ and a greatest inclination $b\asymp L^{-1/3}$. For large $L$ these are distinct. Let $N_1,N_2$ count the tiles at $a,b$ respectively. The total angular energy is $O(L)$, so $N_2 b^2=O(L)$. To get a lower bound on $N_2$, we need to rule out the possibility that the $N_1$ tiles supply almost all the energy.

Choose the diagonal frequency $\sec a$. Along each transport path the [change in phase](../SquarePacking/WastedSpace/TiltScales/Drift.lean#L127) contains the difference $\sec a-\sec\theta_Q$, which vanishes on every tile of inclination $a$. Put $H=N_2 b^2$. After integration, the [phase error](../SquarePacking/WastedSpace/TiltScales/Coherence.lean#L41) costs $O(L(E+H))$.

At this frequency the tiles at $a$ contribute with a common sign to the real part of the diagonal Fourier integral, up to an error. Each contribution has magnitude comparable to $a^2$, so the integrated phase error costs $O(a^2 L(E+H))=O(E+H)$. The tiles at $b$ can cancel at most $O(H)$. The integral over the board is bounded, and the holes contribute at most $E$. This [bounds the total angular energy](../SquarePacking/WastedSpace/TiltScales/Moment.lean#L153) by $O(1+E+H)$. Applying the [boundary estimate](../SquarePacking/WastedSpace/TiltScales/Moment.lean#L192) gives

```math
L\,\mathrm{dist}(L,\mathbb Z)\lesssim 1+E+H.
```

Since $E=o(L)$, this forces $H\asymp L$. Dividing by $b^2$ gives $N_2\asymp L^{5/3}$. The identity $L^2-N_1=E+N_2$ then gives the [other count](../SquarePacking/WastedSpace/TiltScales.lean#L189).

## A half-unit shift reverses the grid phase

Think of a grid line as carrying the phase $e(t)=\exp(2\pi i t)$, where $t$ is its displacement from the integer grid. A full-unit shift leaves the phase at $1$. A half-unit shift takes it to $-1$. Extend a packing in an $a$-by-$b$ rectangle by aligned grids anchored at its four corners. Passing from bottom to top requires the vertical phase to change from $1$ to $e(b)$ across a width $a$. From left to right the horizontal phase changes from $1$ to $e(a)$ across a height $b$. [Exterior grid construction](../SquarePacking/Geometry/RealExteriorGrid.lean)

Inside a tilted tile, subtract its intrinsic coordinates from the two physical coordinates to get the corresponding grid phases. On an entry or exit edge, the relevant intrinsic coordinate is $0$ or $1$, so the tile phase agrees with the uncovered background. On a lateral edge the phase can jump. The proof applies a smooth cutoff to the tilt. Wherever that cutoff is nonzero, the transport direction lies close to the lateral edge, and its normal speed is bounded by a constant times the uncovered area in a fixed neighborhood of the tile. Summing the resulting flux over all tile edges costs at most a constant times the total waste $E=ab-N$. [Edge-flux estimate in Lean](../SquarePacking/Transport/PhaseEdgeFlux.lean#L36)

Let $\theta_Q$ be the signed angle from alignment, and let $A_{\le t}$ be the sum of $\theta_Q^2$ over tiles with $|\theta_Q|\le t$. Here $X\lesssim Y$ means $X\le CY$ for an absolute constant $C$. For sufficiently small $\sigma>0$, phase transport gives

```math
a\lvert e(b)-1\rvert+b\lvert e(a)-1\rvert
\lesssim E/\sigma+A_{\le K\sigma}.
```

At half-integer sides both phase differences equal $2$. To turn this into a bound on $E$, we need to control how much of the mismatch nearly aligned tiles can absorb. [Boundary phase estimate in Lean](../SquarePacking/WastedSpace/BoundaryCost.lean#L23)

## How one Fourier mode measures tilt

Test a tile against the diagonal wave $e(x+y)$. The integral vanishes on an aligned unit square. For a square centered at $(x_Q,y_Q)$ and tilted by a small angle $\theta$, the integral is exactly $-e(x_Q+y_Q)\nu(\theta)$, where

```math
\nu(\theta)=-S(\cos\theta+\sin\theta)S(\cos\theta-\sin\theta),
\qquad S(t)=\frac{\sin(\pi t)}{\pi t},\quad S(0)=1.
```

The two arguments of $S$ move to opposite sides of its simple zero at $1$. This makes $\nu(\theta)$ positive and comparable to $\theta^2$ for small nonzero tilts of either sign. The center phases still vary from tile to tile. The proof multiplies the diagonal wave by a smoothed prediction of the conjugate center phase so that those contributions add. [Signed tile response](../SquarePacking/Fourier/RotatedFrequency.lean#L183) · [Single diagonal moment](../SquarePacking/Fourier/DiagonalMoment.lean#L51)

There are two estimates for the resulting integral. On the tiles it reads off the small-angle energy. Over the whole rectangle the wave cancels, up to the cost of the uncovered area, the cutoff and the derivatives of the smoothed weight. Taking the angular cutoff to be $\tau^2$ and the smoothing radius to be $1/\tau$ gives

```math
A_{\le\tau^2}\lesssim 1+\frac{E}{\tau^2}+\tau E^2.
```

For large waste, put $\tau=E^{-1/3}$. Both error terms then equal $E^{5/3}$, and the angular cutoff is $E^{-2/3}$. Taking $\sigma$ to be a sufficiently small constant times $E^{-2/3}$ in the boundary estimate gives the same order for $E/\sigma$. For bounded waste the coarse estimate $A\lesssim E^2$ permits a fixed cutoff. [Energy bound for every real rectangle](../SquarePacking/Fourier/DiagonalRigidity.lean#L61) · [Choice of scale in Lean](../SquarePacking/Fourier/DiagonalRigidity.lean#L102)

## Why the distance to an integer appears

Write $\lVert t\rVert$ for the distance to the nearest integer. Since $\lvert e(t)-1\rvert=2\sin(\pi\lVert t\rVert)\ge4\lVert t\rVert$, the boundary estimate yields

```math
P=\max\lbrace a\lVert b\rVert,b\lVert a\rVert\rbrace\lesssim E+E^{5/3}.
```

Every packing therefore has $E\gtrsim\min\lbrace P,P^{3/5}\rbrace$. For a square put $p=x\lVert x\rVert$. Taking the best packing gives $W(x)\gtrsim\min\lbrace p,p^{3/5}\rbrace$. At $x=k+\tfrac12$ the distance is exactly $1/2$. More generally, at $x=k+r$ with $0<r<1$ fixed it is $\min(r,1-r)$, giving $W(k+r)=\Theta_r(k^{3/5})$ by the [two-sided bound in Lean](../SquarePacking/WastedSpace/Orientations.lean#L150). [Rectangle and square lower bounds](../SquarePacking/WastedSpace.lean#L22) · [Fixed fractional part](../SquarePacking/WastedSpace.lean#L68)

The linear branch is visible just above an integer. At $x=k+1/k^2$ with $k\ge3$, the grid of $k^2$ squares fits, and area alone rules out one more tile. Thus $W(x)=2/k+1/k^4$, while $p=1/k+1/k^4$.

## Approaching an integer from below

One absolute constant $c>0$ works for every sufficiently large integer $k$ and every shortfall in the half-interval below it.

```math
W(k-\delta)\ge c k^{3/8},\qquad 0<\delta\le\tfrac12.
```

A horizontal section of width $k-\delta$ can contain at most $k-1$ central chords of unit tiles. This leaves at least $1-\delta\ge\tfrac12$ to account for on each tested line. Measuring waste in the actual container preserves this half-unit even when $\delta$ depends on $k$. The proof also gives $W(a,b)\gtrsim\max\lbrace b^{3/8},b/a\rbrace$ for integer heights $b$ sufficiently large and widths $a\ge1$ within half a unit strictly below an integer. [Square and rectangle bounds](../SquarePacking/WastedSpace/BelowInteger.lean#L126) · [Phase estimate on real sections](../SquarePacking/Transport/RealSectionDefect.lean)

For a prescribed count $n=k^2-m$, $0\le m\le k$, the verified consequence is $s(n)^2-n\ge\min\lbrace m,c k^{3/8}\rbrace$. The full proposed profile for $W(k-\delta)$ also has terms $k^{6/11}\delta^{3/11}$ and $k^{3/5}\delta^{2/5}$. Proving that profile requires the other two lower bounds and a matching packing construction. [Prescribed-count theorem](../SquarePacking/WastedSpace/BelowInteger.lean#L192)

## Noninteger optima

Let $L=k-r$ with $0<r<1$ and set $U=U(k,r)=\max\lbrace\sqrt k,(k^2r)^{1/3}\rbrace$. A two-orientation packing beating the $(k-1)$ by $(k-1)$ grid has [waste at least a constant times $U$](../SquarePacking/WastedSpace/NonintegerOptima/Comparison.lean#L47). For $r\le1/2$ this follows from the lower bound below $k$. Otherwise the first extra tile above $k-1$ forces $1-r\gtrsim(k-1)^{-1/3}$, so the two-orientation bound above the grid gives the same conclusion.

**One angle shared by many rectangles.** For $0<r\le2$, take $q$ to be the integer part of $\min\lbrace k^{1/7},(k/r)^{1/11}\rbrace$. In each band the main stacks leave two ends. Cut the ends into slices of height $q^3$. The inscribed rectangles have varying widths, each at least $4q^2$. The [rectangle lemma](../SquarePacking/WastedSpace/NonintegerOptima/Rectangle.lean#L58) fills each one with upright tiles and a single common tilt, losing at most $27q^2$ per rectangle. Its angle satisfies $\cos\gamma=1-q^{-2}$. In a band of height $h$ the [loss per end](../SquarePacking/WastedSpace/NonintegerOptima/Slices.lean#L53) is at most $34h/q$.

Together the stacks and the four ends [cost at most $422k/q^4$](../SquarePacking/WastedSpace/NonintegerOptima/Construction.lean#L38). The [relative estimate](../SquarePacking/WastedSpace/NonintegerOptima/Upper.lean#L129) gives

```math
W_3(k-r)(k/2)^{1/33}\le6752\,U(k,r).
```

Thus the waste is [uniformly of smaller order than $U$](../SquarePacking/WastedSpace/NonintegerOptima/Upper.lean#L150). Moving the side down by $t=cU/k$ costs at most $2cU$ in area. Since $U^2\ge k$, we have $U(k,r+t)\le2U(k,r)$ for small $c$, even if the new side crosses an integer. This leaves room for [more tiles at the smaller side](../SquarePacking/WastedSpace/NonintegerOptima/Comparison.lean#L104). At a noninteger minimum the count necessarily beats the smaller grid. This proves the [two-orientation criterion](../SquarePacking/WastedSpace/NonintegerOptima/Optimal.lean#L49).

**Allowing both signs.** Suppose $0<r\le1/2$ and all inclinations belong to $\lbrace a,b\rbrace$, with $a\le b$. The [middle-height and boundary estimates](../SquarePacking/WastedSpace/NonintegerOptima/Height.lean#L128) give

```math
L\lesssim E^2,\qquad rL\lesssim E+E^3/L.
```

When $b$ is much larger than $E/L$, most tiles have inclination $a$. A [bound on the energy of the low tiles](../SquarePacking/WastedSpace/NonintegerOptima/Energy.lean#L70) uses the gap $a\le b/2$ to replace the cutoff at $a$ by a smoother one at $b/2$. Their energy density is bounded by $a^2$. Losing width $O(E/v)$ at transport cutoff $v$ therefore costs $O(a^2LE/v)$. Choose $v$ a sufficiently large multiple of $E/L$ to absorb this term. A [unit-frequency estimate at the centres](../SquarePacking/WastedSpace/NonintegerOptima/Centers.lean#L162) then gives [the required energy bound](../SquarePacking/WastedSpace/NonintegerOptima/Separated.lean#L137). Reversing a tilt does not change the diagonal coefficient.

At a noninteger unrestricted optimum with $0<r\le1/2$, the [count just below the minimum](../SquarePacking/WastedSpace/NonintegerOptima/Optimal.lean#L89) bounds the actual waste by $o(U)$. Delete the tiles outside any two chosen inclinations. The remaining packing costs at least a constant times $U$ in waste, so the deleted tiles account for at least that order. For $r>1/2$, the [two forced tilt intervals above the lower grid](#tilted-tiles-above-a-grid) and the nearly upright majority give [three disjoint groups](../SquarePacking/WastedSpace/NonintegerOptima/Above.lean#L65). Even the smallest has order at least $L^{6/5}$. Together these arguments give [the exception count for every noninteger optimum at large counts](../SquarePacking/WastedSpace/NonintegerOptima/Exceptions.lean#L70).

## Strict compression

In the [deletion problem](../results/orientations.md#strict-compression), put the smaller square in the original integer container. Here $E=k^2-n$ counts deletions, including the cost of reducing the side. Lean's lower bounds only need the width to be strictly less than $k$. The height may still equal $k$.

**Two small inclinations.** Write $A(t)$ for the sum of squared inclinations up to $t$ and $N(a,b)$ for the number of inclinations in $(a,b]$, counted with multiplicity. The [middle-height test](../SquarePacking/WastedSpace/CompressionAngles/Chords.lean#L23) pays for tiles above $b$ by projecting their union, tiles in $(a,b]$ individually, and tiles up to $a$ by the phase estimate. For suitable $K$ and small $t$ this gives

```math
k\lesssim E+A(\pi/4)+ak\bigl(E/t+A(Kt)\bigr)+bN(a,b)+E/b.
```

Take $Kt=E^{-2/3}$, $a$ a small multiple of $E^{-5/3}$ and $b$ a large multiple of $E/k$. Then $A(Kt)\lesssim E^{5/3}$. If $k/E^{5/2}$ is large, the middle band must contain order at least $k^2/E$ tiles. The projection estimate also puts a positive fraction of all tiles below $b$. The energy bound puts [at least half the grid count](../SquarePacking/WastedSpace/CompressionAngles/Low.lean#L150) below a suitable multiple of $E^{5/6}/k$, strictly below $a$.

**Two larger inclinations.** Combine the [compression inequality](../SquarePacking/WastedSpace/CompressionAngles/Energy.lean#L23) with the tilt estimate at $\lambda=t=v=E^{-1/2}$ and $d=E^{-1}$. This gives

```math
k\lesssim E^{5/2}+N(E^{-1},2E^{-1/2}).
```

The interval lies above $b$. If no inclination exceeds its upper endpoint, the bounded-tilt estimate gives $A(\pi/4)\lesssim E^{3/2}$, forcing $k\lesssim E^{5/2}$ again. Thus [three inclinations cannot suffice](../SquarePacking/WastedSpace/CompressionAngles/Lower.lean#L96) when $E$ is a sufficiently small multiple of $k^{2/5}$.

**Counting all four populations.** At $E=O(k^{3/8})$ the first two counts are $\Omega(k^2)$ and $\Omega(k^{13/8})$. Put $x=k^{1/8}$. Compression forces $A(B/x^2)\gtrsim x^5$ for sufficiently large $B$. The [two interval tests](../SquarePacking/WastedSpace/TiltScales/Simultaneous.lean#L69) apply with this choice of $x$ and give counts of order at least $x^9$ and $x^6$. For [any list of $j$ inclinations](../SquarePacking/WastedSpace/CompressionAngles/Populations.lean#L82) with $1\le j\le3$, one of the first $j+1$ intervals is missed.

**Fitting the three-orientation packing.** Set $q=\lceil k^{1/5}\rceil$ and $W=4q^2$. Both bands use the same stack angle. A [common column angle](../SquarePacking/WastedSpace/CompressionAngles/Lift.lean) fits all four ends. The [tilted columns](../SquarePacking/WastedSpace/CompressionAngles/Columns.lean) meeting any row form an initial segment, leaving two gaps for [upright tiles](../SquarePacking/WastedSpace/CompressionAngles/Rows.lean). Counting the occupied slots by column gives the [loss per end](../SquarePacking/WastedSpace/CompressionAngles/Uniform.lean) of at most $32q^2$. The [assembled square](../SquarePacking/WastedSpace/CompressionAngles/Stacks.lean#L72) loses at most $146q^2$, so [Lean gives](../SquarePacking/WastedSpace/CompressionAngles/Three.lean#L20) $D_3(k)\le150k^{2/5}$ for $k\ge10^{15}$.

**Where the fourth angle saves tiles.** Take $q=\lceil k^{1/8}\rceil$, $B=q^5$ and $W=4q^4$. Rounding each upright row separately could cost order $q^4$. A [single aligned cut](../SquarePacking/WastedSpace/CompressionAngles/Alignment.lean#L30) controls the rounding error for every [interior row](../SquarePacking/WastedSpace/CompressionAngles/Middle.lean). The cut leaves three walls, one with a different slope. The [wall construction](../SquarePacking/WastedSpace/CompressionAngles/Wall.lean#L60) reserves extra width for the difference and resets each block using the actual slope. All [three walls](../SquarePacking/WastedSpace/CompressionAngles/Walls.lean) can then reuse the column angle with just one additional tilt.

Each wall loses at most $1000q^3$ tiles relative to its area. Including the rows and columns gives a [loss per end](../SquarePacking/WastedSpace/CompressionAngles/EndBound.lean) of at most $4000q^3$. Both [bands](../SquarePacking/WastedSpace/CompressionAngles/Band.lean#L107) use the same four signed angles. The [whole square](../SquarePacking/WastedSpace/CompressionAngles/Square.lean#L23) loses at most $17000q^3$ tiles relative to $k^2$. Rounding $q$ gives [the bound](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33) $D_4(k)\le18000k^{3/8}$ for $k\ge10^{32}$.

**Counting the exceptions.** Start with the upright core, then include the long stacks, then the end columns and upright rows. The remaining regions have area of order at most $q^{13}$, $q^9$ and $q^6$, respectively. Passing from signed angles to [nested lists of inclinations](../SquarePacking/WastedSpace/CompressionAngles/Lists.lean#L48) gives all three matching upper bounds in one packing. Discarding further tiles gives the [interval of exact side lengths](../SquarePacking/WastedSpace/CompressionAngles/Interval.lean#L55). Every packing below side $k$ in this interval has more than $ck^{2/5}$ tiles outside any three inclinations, by the [exception bound](../SquarePacking/WastedSpace/CompressionAngles/Populations.lean#L146).

## Adding squares to a grid

At side $k+\varepsilon$, remove the interval $[0,\varepsilon)$ from each coordinate period and assign density $1/(1-\varepsilon)$ on the remainder. The product integrates to $k^2$ on the board. Its absolute error against uniform area on a rotated tile is at most $24\varepsilon$ for $0<\varepsilon\le1/2$. Daniel proved the sharper one-sided loss bound $8\varepsilon\theta^2$ for a tile of inclination $\theta$. His slit stability and Fourier estimates then give $s(k^2+m)-k\gtrsim\max\lbrace k^{-1/2},m^{3/8}k^{-5/8}\rbrace$ for $1\le m\le k$. [Original test](../SquarePacking/WastedSpace/AboveInteger.lean) · [Signed tile estimate](../vendor/evand/above-int/AboveInt/SignedTileBound.lean#L1869) · [Combined bound](../vendor/evand/above-int/AboveInt/SqrtAboveInteger.lean#L847)

Multiplying the retained weight by $1+100\varepsilon(p(x)+p(y))$ and normalizing again singles out nearly aligned tiles whose centres deviate from the grid in both coordinates. The formal proof uses a continuous piecewise-linear axial function $p$ that vanishes near integers. For sufficiently small $\varepsilon>0$, every packing of more than $k^2$ tiles at side $k+\varepsilon$ has uncovered area $E\ge c\varepsilon^{-3/2}$. The constant is uniform in the packing and in $k$. [Manuscript](../papers/one-more-square-above-a-grid.pdf) · [Waste obstruction](../SquarePacking/WastedSpace/GridThreshold.lean#L430)

The modified test has board mass $k^2$ and a tile of inclination $\theta$ loses at most $808\varepsilon\theta^2$. If either centre phase is within $1/10$ of an integer, a sufficiently small tilt and slit width give tile mass at least one. To prove this sign, dissect the tile into a lattice fundamental region, two overlaps and a central hole. When the slits remove at most $\theta^2/80$ from the overlaps, the unmasked axial gain pays for the loss. For larger losses, either the original test already has enough surplus or the slits cover the middle $`98\%`$ of each short projection. In the latter case the retained corners of the hole can be matched to disjoint retained pieces of the overlaps. This treats every position of the slit endpoints. [Uniform tile estimate](../SquarePacking/WastedSpace/GridThreshold/Weight.lean) · [Dissection](../SquarePacking/WastedSpace/GridThreshold/TileDissection.lean) · [Small overlap loss](../SquarePacking/WastedSpace/GridThreshold/OverlapSign.lean) · [Slit coverage](../SquarePacking/WastedSpace/GridThreshold/Retention.lean) · [Four-corner comparison](../SquarePacking/WastedSpace/GridThreshold/CoreSign.lean)

### The explicit tile margin

Let $\rho_1,\rho_2$ be the distances of the two centre coordinates from the nearest half-integers. Suppose $\min_i\rho_i\le1/10$ and $\max_i\rho_i\ge1/20$. For slit width $0<\varepsilon\le1/200$ and inclination $0\le\theta\le1/100$, Lean proves the [explicit margin](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L60) of Section 7 of [Tilt scales and one extra square](../papers/tilt-scales-and-one-extra-square.pdf),

```math
\int_Q H\ge1+4\varepsilon\theta^2.
```

An [upright tile](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L20) has mass exactly one at every translation. For positive inclination, write $\Delta=\sec\theta-1$. Let $B$ be the total area removed from the two overlap rectangles by the slits and $F$ the area removed from the hole. The unweighted deficit before normalization is $B-F$.

The formal proof compares [parallel sections](../SquarePacking/WastedSpace/GridThreshold/OverlapSections.lean#L102) of the hole and an overlap. On each line perpendicular to the short projection, the hole section is at least $3/2$ as long as the overlap section. A [quarter turn](../SquarePacking/WastedSpace/GridThreshold/OverlapSections.lean#L146) gives the other comparison. The coordinate at distance at least $1/20$ ensures that at most one slit meets a short projection, so we can charge that cut to the hole just once. The two cuts through long projections cost at most $2\varepsilon\Delta$ together. Thus $B\le 2F/3+2\varepsilon\Delta$.

On the slits, one axial term vanishes and the other is at most one. Removing the slits therefore costs at most $100\varepsilon B$ in the perturbation. Since $100\varepsilon\le1/2$, [the combined cost](../SquarePacking/WastedSpace/GridThreshold/SlitMargin.lean#L116) is at most $3\varepsilon\Delta$. The [unmasked axial gain](../SquarePacking/WastedSpace/GridThreshold/AxialTest.lean#L202) contributes at least $20\varepsilon\Delta$. With $J$ the mass of the unnormalized weight on a unit cell, this gives the [stronger estimate](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L41)

```math
J\left(\int_Q H-1\right)\ge17\varepsilon\Delta.
```

Now $J\le2$ and $\Delta\ge\theta^2/2$ give the stated margin. The [rational examples](../verification/external/orientations/README.md#signed-tile-margin) integrate over clipped polygons independently of the section argument.

### Summing over a packing

The [weak sign](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L80) also covers tiles with both phase distances below $1/20$. For this step Lean takes $\varepsilon$ and all inclinations at most $10^{-12}$. For $k^2+m$ tiles let $S$ be the angular energy where **both** phase distances exceed $1/10$, and $S_\ast$ the energy where **at least one** distance is at least $1/20$. Write $Y$ for uncovered area outside the slits and $A$ for total angular energy. The [packing theorem](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L116) gives

```math
m+Y/2+4\varepsilon(S_\ast-S)\le808\varepsilon S,\qquad A\le40E+41S.
```

Since $S_\ast\ge S$, this implies the [bound used in the grid argument](../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L155), $m+Y/2+\varepsilon S_\ast\le809\varepsilon S$.

For the cutoff at inclination scale $K\varepsilon$, let $X$ be the retained angular energy and $Y$ the uncovered area outside the slits. The grid-cell proof, including the thin outer border, gives $m+Y/4\le 808\varepsilon X$. For any square board the number $M$ of small tiles missing both grid lines satisfies $M\le C(E+\mathcal A)^2$, where $\mathcal A$ is the total squared inclination. Lean also bounds the diagonal Fourier sum for a given smooth phase, with an absolute coefficient on $Y/(K\varepsilon)$. [Cell cancellation](../SquarePacking/WastedSpace/GridThreshold/Cells.lean) · [Transverse count](../SquarePacking/WastedSpace/GridThreshold/PhaseCount.lean) · [Axial packing estimate](../SquarePacking/WastedSpace/GridThreshold/AxialPacking.lean) · [Diagonal sum and tile response](../SquarePacking/WastedSpace/GridThreshold/FourierCells.lean)

At the transport scale $\tau=\sqrt{\varepsilon}$, the averaged excess secant has total variation at most $C(\varepsilon E+\tau Y)$. The predicted phase on each board section differs from the tile phase in $L^1$ by at most $C(E+Y/\tau)$. Averaging the two predictions at radius $1/\varepsilon$ gives a smooth diagonal test $\psi$. Its weighted centre error is at most $C_K(\varepsilon E^2+\tau EY)$, and $\int_{\mathbb R^2}|\psi_{xy}|\le C\varepsilon E^2$. The inclination-weighted first and pure second derivatives on the tiles also cost at most $C_K(\varepsilon E^2+\tau EY)$. Together these prove the Fourier estimate for arbitrary square packings. [Section prediction](../SquarePacking/WastedSpace/GridThreshold/PhasePrediction.lean) · [Smoothed centre error](../SquarePacking/WastedSpace/GridThreshold/SmoothedCenters.lean) · [Mixed derivative](../SquarePacking/WastedSpace/GridThreshold/SmoothedMixed.lean) · [Tile derivative estimates](../SquarePacking/WastedSpace/GridThreshold/SmoothedDerivatives.lean)

Combining the tile sign, transverse count and Fourier estimate proves the waste obstruction and the lower bound $s(k^2+m)-k\ge a(k^{-2/5}+m/k)$ for all $1\le m\le k$. The grid count remains exactly $k^2$ for $0\le t<a k^{-2/5}$ at side $k+t$, so $W(k+t)=2kt+t^2$ there. For the matching upper bound Lean uses the [three-orientation construction](../results/orientations.md#the-cost-of-limiting-orientations). It supplies the waste estimate needed to invert the count and gives an actual packing of exactly $k^2+m$ tiles. [Uniform side lower bound](../SquarePacking/WastedSpace/GridThreshold.lean#L437) · [Exact grid plateau](../SquarePacking/WastedSpace/GridThreshold.lean#L481) · [Extra-tile construction](../SquarePacking/WastedSpace/OrientationThreshold.lean#L162) · [Minimum side](../SquarePacking/WastedSpace/OrientationThreshold.lean#L182) · [Bui](https://arxiv.org/abs/2508.04603v2) · [McClenagan](https://arxiv.org/abs/2602.01484)

### The uniform additive gap

Let $L=k+r$ with $0<r\le1/2$ and let $E$ be the uncovered area in a packing of $N$ tiles. Either $E\ge kr$, or $N-k^2>Lr$. In the second case the [grid estimate](../SquarePacking/WastedSpace/TiltScales/GridEnergy.lean#L80) controls the surplus using the sum $A(t)$ of squared inclinations up to $t$. Put $x=k^{1/5}$ and take $t=x^{-2}$. Cancelling $r$ and using the [diagonal estimate](../SquarePacking/Fourier/DiagonalRigidity.lean#L61) at scale $1/x$ gives

```math
k\le8A(x^{-2})+DEx^2
\le 8C(1+Ex^2+E^2/x)+DEx^2.
```

Divide by $k=x^5$. The right side is $8C/k+(8C+D)u+8Cu^2$ with $u=E/x^3$, so $u$ is bounded away from zero for large $k$. This [proves](../SquarePacking/WastedSpace/AboveGridWaste.lean#L89) the lower bound of order $\min\lbrace kr,k^{3/5}\rbrace$ in [Gerko's Theorem 3(a)](https://hexagonmath.org/pdf/2611.01452v1#page=2). The grid and the three-orientation staircase give the matching upper bound.

For $n=k^2+m$ with $1\le m\le(2-\eta)k$, take $L$ to be the optimal side under the chosen orientation limit. The [first extra tile](#adding-squares-to-a-grid) forces $L-k\gtrsim k^{-p}$ with $p=2/5$ for unrestricted packings and $p=1/3$ for [two orientations](#adding-tiles-with-one-or-two-orientations). When $L-k\le1/2$, the transition bounds give waste of order at least $k^{1-p}$. Otherwise the [all-count upper bounds](../results/orientations.md#upper-bounds-for-every-tile-count) keep $L$ at distance at least $\eta/4$ from the next integer for large $k$, and the same lower order follows from the bounds away from integers.

Write $y=k+m/(2k)$. The prescribed count leaves at least the minimum waste at $L$, while $y^2-n\le1$. Thus $L^2-y^2\gtrsim_\eta k^{1-p}$, and division by $L+y$ gives the [additive lower bound](../SquarePacking/Finite/UniformGap.lean#L156). Three orientations attain the unrestricted order.

For $m=\lfloor\alpha k\rfloor$, rounding changes $y$ by at most $1/(2k)$. The [fixed-tilt construction](../SquarePacking/Finite/Goebel/FixedTilt.lean#L55) chooses the stack height and tilt before the grid size. The [cutoff bounds](../SquarePacking/Finite/GridCutoffs.lean#L88) show that this restriction preserves the order of the starting grid for two orientations. [Paper](../papers/extra-squares-and-a-fixed-tilt.pdf)

## Averaging the ends of tilted rows

How much of the extra area at side $k+3/5$ can we fill using one tilt alongside the upright grid? Write $G_2(k)$ for the largest integer $r$ such that $s_2(k^2+r)<k+3/5$. For every integer $k\ge1$, put $x=(5k)^{1/3}$. Then

```math
G_2(k)>\frac65 k-\frac65 x^2-2x+\frac52,
\qquad W_2(k+3/5)<4k^{2/3}.
```

The first estimate is strict in both the count and the side. The tilt can depend on $k$. For [fixed tilts and smaller starting sizes](../results/orientations.md#tilted-rows-below-three-fifths), choose the rows and the columns at each end explicitly.

![A strip with 27 rows of 14 tilted squares and 35 upright squares at each end.](assets/tilted-row-strip.svg)

This strip holds $27\cdot14+2\cdot35=448$ squares. Its gain over the $13\times34$ grid is six. Two strips [joined by a quarter turn](../SquarePacking/Finite/TiltedRows/Join.lean#L43) contribute the sum of their gains without introducing another tilt.

For the general bound, choose $N$ squares per row with cosine $c$ and sine $\sigma$ so that $Nc+\sigma=N-2/5$. The strip has nominal width $N-1$. Reserve at least one unit of space along its length after fitting the rows. Slide them together by a uniform amount $u$ in $[0,1]$. The supporting line at one end gives an upright column of height $\lfloor a+u\rfloor$, with mean $a$. At the other end the lift decreases by $u$. [Averaging both sets of columns](../SquarePacking/Finite/TiltedRows/Average.lean#L36) removes every floor from the estimate. Each strip has a position attaining at least its mean.

The leading loss relative to $6k/5$ is $4k/\sqrt{5N}+2N$, minimized at $N=x^2/5$. The choice $N=\lfloor x^2/5+2x/3+1/2\rfloor$ controls the next term as well for $k\ge47$. The [scalar checks](../verification/external/tilted-rows/arithmetic.py) leave a strict margin in the count. [Continuity](../SquarePacking/Finite/TiltedRows/Envelope.lean#L105) then lets us reduce the side and choose the rows and lifts again. For smaller $k$ the grid or the strip above suffices.

Finally $W_2(k+3/5)\le6k/5+9/25-G_2(k)$. The closed bound implies the stated waste estimate for $k\ge512$. The [integer check](../verification/external/tilted-rows/certificates.py) handles the smaller boards with at most one tilt in addition to upright. [Paper](../papers/tilted-rows-above-a-square-grid.pdf#page=5) · [Lean waste bound](../SquarePacking/Finite/TiltedRows/Envelope.lean#L146)

## Adding tiles with one or two orientations

Suppose $k^2+m$ tiles fit at side $k+\varepsilon$ with $m\ge1$ and $\varepsilon>0$ sufficiently small. Two facts about this same packing give the [orientation thresholds](../results/orientations.md#adding-tiles-to-a-grid).

**Two angles close to upright.** Place two small squares in each unit cell at fractional coordinates $[.07,.08]\times[.07,.08]$ and $[.92,.93]\times[.07,.08]$. Multiply the difference of their indicators by the column number divided by $k$. Adding $\varepsilon/8$ times this function to the signed test preserves its cell means. On an exceptional tile the first square samples a strictly later column than the second. The resulting gain pays for the deficit whenever $k\alpha_Q^2$ is sufficiently small. On the remaining tiles the strict margin covers the possible loss, and the correction integrates to zero when both phases are close to the grid.

The [cutoff argument](../SquarePacking/WastedSpace/OrientationThreshold/Test.lean#L208) therefore finds a tile with $\alpha_Q\lesssim\varepsilon$ and $k\alpha_Q^2\gtrsim1$. If all orientations except the least inclined one were farther than $B\varepsilon$ from upright, the [chord estimate](../SquarePacking/WastedSpace/Chords/Obstruction.lean#L47) would give $k\alpha_Q^2\lesssim E/(kB\varepsilon)\lesssim1/B$ on that tile. Taking $B$ large forces [two distinct orientations](../SquarePacking/WastedSpace/OrientationThreshold/Separation.lean#L80) within $O(\varepsilon)$ of upright. This already rules out one orientation.

**A lower bound on the largest tilt.** Let $b$ bound all inclinations. Suppose $b^2 k\varepsilon$ is small. Area gives $k\varepsilon\gtrsim1$ and $E\le3k\varepsilon$, so both $b$ and $b^2 E$ are small. The [localized Fourier test](../SquarePacking/WastedSpace/OrientationThreshold/Moment.lean#L192) shows that

```math
S\lesssim E+bA+b^2E(E+A).
```

The phase factor $((z^{-1}-1)/2)^2$ gives $-|z-1|^2/4$ after multiplication by the unit phase $z$. The product in two coordinates is nonnegative and bounded below on exceptional tiles. Substituting the estimate for $S$ into $A\le40E+41S$ and absorbing the terms involving $A$ gives [$A\lesssim E$](../SquarePacking/WastedSpace/OrientationThreshold/Energy.lean#L63).

The formal proof counts exceptional tiles using a [discrete version of the determinant argument](../SquarePacking/WastedSpace/OrientationThreshold/Pairing.lean#L120). The same two probes measure mass crossing a vertical grid edge. Interchanging the axes measures mass crossing a horizontal edge. Each exceptional tile contributes to both at a common endpoint. Summing the horizontal flux up to each row gives a [potential](../SquarePacking/WastedSpace/OrientationThreshold/Potential.lean) whose successive differences detect those contributions. The transverse errors pair only within one cell, where at most nine tile centres can lie. For $D=Y+2S_\ast$ the resulting count is

```math
M\lesssim D(D+E)+A.
```

The signed estimate gives $D\lesssim S$ and $S\gtrsim1$. Thus $M\lesssim SE$ and $0<S\le b^2 M\lesssim b^2 k\varepsilon S$. This proves [$b^2 k\varepsilon\gtrsim1$](../SquarePacking/WastedSpace/OrientationThreshold/Cap.lean#L23) for any number of orientations. With two, $b=O(\varepsilon)$, giving $\varepsilon\gtrsim k^{-1/3}$. Area supplies the additional $m/k$ term for $1\le m\le k$.

## The paper and the Lean proof

Both proofs use one diagonal mode and the energy estimate above. The paper integrates the phase error over a strip. Lean verifies the edge-flux bound separately and obtains the phase predictions using the November proof’s regularized fields, with an estimate for the characteristics it discards. It bounds the interaction of the two transported densities in incoming coordinates. For Fourier cancellation it uses centered primitives on the rectangle and bounds the cubic remainder in the tile response. The November proof used a product of Fejér kernels and a four-copy construction at half-integer sides. [Revised paper](../papers/the-cost-of-half-a-unit-in-square-packing.pdf) · [Lean phase predictions](../SquarePacking/Transport/RealPrediction.lean#L197) · [Transverse density bound](../SquarePacking/Transport/JointFlow.lean#L109) · [November version](https://github.com/Hakkush-07/square-packing/tree/e12e5458523741d8fd8258ff3e1179d971898f19) · [Verification commands](verification.md#lean-proofs)
