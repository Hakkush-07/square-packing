# Cubic waste and strict compression

[All results](../README.md#results) · [Notation](notation.md) · [Finite cube packings](finite-cube-packing.md) · [Hypercubes](hypercube-packing.md) · [Lean coverage](#lean-verification-of-the-cubic-asymptotics) · [Verification](verification.md)

How much volume must go unused at a given side length? How many cubes must come out of a full grid before the rest fit in a smaller box? The answers measure two different costs. Tiles may rotate independently, with disjoint interiors.

- At side $L$ let $P_d(L)$ be the maximum number of unit $d$-cubes that fit. The waste is $W_d(L)=L^d-P_d(L)$. At an integer it vanishes.
- The first number of deletions that permits compression is $D_d(k)=c_d^{\ast}(k)+1=\lim_{L\uparrow k}W_d(L)$. For $n$ tiles packed at $L<k$, the deletion count $k^d-n$ includes both the uncovered volume $L^d-n$ and the volume removed by shrinking the box.

At a given grid side $k$, abbreviate $c_i^{\ast}(k)$ to $c_i$ for dimensions $i=2,3$. The symbols $\lesssim$ and $\gtrsim$ allow constant factors.

| Question | Mathematical result | Status and proof |
| --- | --- | --- |
| [How much volume must go unused?](#wasted-volume-at-real-side-lengths) | $W_3(L)\lesssim L^{3/2}$ for every $L\ge1$, with a construction for rectangular boxes as well. | Unconditional construction in Section 10, verified in [Lean](../SquarePacking/CubePacking/CubicWaste.lean#L82). |
| [Is this order sharp?](#phase-transport-at-nonintegral-sides) | Assuming the boundary phase estimate, $W_3(k+r)=\Theta_r(k^{3/2})$ for each fixed $0<r<1$, including $r=1/2$. | Theorem 1.3 gives the lower bound. The derivation of its phase estimate in Section 5 is under review. |
| [How many deletions suffice to shrink the grid?](#the-shell-construction-and-strict-compression) | $c_3\lesssim k^{11/8}$ by adding shells with planar packings on their faces. | [Complete Lean proof](../SquarePacking/CubePacking/Asymptotics/DeletionUpper.lean#L20) using the four-orientation construction. |
| [How many deletions are necessary?](#a-lower-bound-from-the-planar-coefficient) | The lower limit of $D_3(k)/k^{3/8}$ is at least $(39/28)C_\ast=30.1550019\ldots$. | [Lean and one orientation check](verification.md#finite-transfers-from-the-plane). |
| [What would the counting estimate imply?](#local-conservation-and-the-deletion-count) | The selected-line counting estimate would give $c_3\gtrsim k^{13/12}$. | Lean verifies the deduction in Theorem 1.2. The derivation of its counting estimate in Section 7 is under review. |
| [What do the newer estimates give?](#further-draft-bounds) | $k^{8/7}\lesssim c_3\lesssim k^{14/11}$ | Separate draft arguments. The lower bound uses local conservation. The upper construction is independent of it. |
| [What transfers from the plane?](#packing-cubes-in-three-dimensions) | $W_3(L)\ge W_2(L)/3$ for $L\ge1$. A planar obstruction with $j\ge2$ deletions gives a cubic obstruction with $j+1$ deletions. | Lean reductions with [external orientation checks](verification.md#finite-transfers-from-the-plane). |
| [How many cubes can we remove and still force side $k$?](#nine-ten-and-eleven-deletions-from-a-cubic-grid) | [Seven](#seven-deletions-from-a-cubic-grid) from $k=5$, nine from $11$, ten from $16$ and eleven from $32$. | [Lean + computation](verification.md#finite-transfers-from-the-plane) with [local and cited planar bounds](grid-deficiency.md#guarantees-for-larger-grids). Sides 5–8 use [weighted planes](verification.md#weighted-planes). |

The [transfer paper](../papers/from-square-packing-to-cube-packing.pdf) gives the finite bounds and the lower limit. The [working manuscript on cubic asymptotics](../papers/asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.pdf) contains the direct construction and the analytic arguments under review. [Transfer source](../papers/from-square-packing-to-cube-packing.tex) · [Asymptotics source](../papers/asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.tex)

## Wasted volume at real side lengths

For $N\ge1$, every rectangular box with three lengths in $[N,2N]$ admits a packing with waste at most $CN^{3/2}$. Lean uses the unoptimized constant $`C=65\,536\,000\,000`$. In particular,

```math
W_3(L)\le C L^{3/2}\quad(L\ge1),\qquad
W_3(k+r)\le C k^{3/2}\quad(k\ge1,\;0\le r\le1).
```

The second estimate holds even if the fractional part varies with $k$. [Box theorem](../SquarePacking/CubePacking/CubicWaste.lean#L36) · [Pointwise bound](../SquarePacking/CubePacking/CubicWaste.lean#L82) · [Asymptotic bound](../SquarePacking/CubePacking/CubicWaste.lean#L87) · [Uniform estimate](../SquarePacking/CubePacking/CubicWaste.lean#L97) · [Half-integers](../SquarePacking/CubePacking/CubicWaste.lean#L104)

**Adjusting the height.** Section 10 of the [manuscript](../papers/asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.pdf) first allows a sloping roof. Take unit-thick slices across it, each with a slightly different usable height. In a strip with fixed sloping walls, start with ordinary rows and finish with tilted columns. Changing one row from tilted to ordinary raises the top by $1-\cos\theta$. At height scale $H$ this step is between $2/H$ and $3/H$, and both arrangements fit an integer number of tiles across the strip. Each slice can now adjust its height without moving the walls. [Choosing the tilt](../SquarePacking/CubePacking/CubicWaste/Tilt.lean#L41) · [Adjustable strip](../SquarePacking/CubePacking/CubicWaste/Strip.lean#L79)

The two ends have opposite slopes. Counting them together cancels the slope terms. Integer cuts split off smaller pieces with one sloping face, and a grid fills the final narrow ends. A second subdivision removes the requirement that two lengths be integers. This proof uses no planar packing bound. [End regions](../SquarePacking/CubePacking/CubicWaste/Subdivision.lean#L149) · [One sloping face](../SquarePacking/CubePacking/CubicWaste/Roof.lean#L152) · [Real side lengths](../SquarePacking/CubePacking/CubicWaste/Boxes.lean#L142)

### One common axis and locally axial packings

In the construction, every tile has an edge parallel to some container axis. This is called **locally axial**. The choice of axis may vary from tile to tile. If all $n$ tiles share a single container direction, each line in that direction cuts at most $\lfloor L\rfloor$ whole unit lengths of tile interior. Integration gives

```math
n\le\lfloor L\rfloor L^2.
```

Consequently at half-integer sides the common direction forces waste at least $L^2/2$. At any side below a positive integer $k$ it requires at least $k^2$ deletions from the grid. [Locally axial construction](../SquarePacking/CubePacking/CubicWaste.lean#L74) · [Common-axis count](../SquarePacking/CubePacking/Asymptotics/CommonAxis.lean#L46) · [Half-integer waste](../SquarePacking/CubePacking/Asymptotics/CommonAxis.lean#L68) · [Strict deletions](../SquarePacking/CubePacking/Asymptotics/CommonAxis.lean#L80)

## The shell construction and strict compression

Adding a shell to a cube of side $L$ gives a recurrence. Pack three new face slabs by extruding planar packings through one unit of thickness. Fill each of the three edge boxes with $\lfloor L\rfloor$ tiles and the corner with one more. The count, its waste equivalent and the left limit at an integer give

```math
\begin{aligned}
P_3(L+1)&\ge P_3(L)+3P_2(L)+3\lfloor L\rfloor+1 &&(L\ge0),\\
W_3(L+1)&\le W_3(L)+3W_2(L)+3(L-\lfloor L\rfloor) &&(L\ge0),\\
D_3(k+1)&\le D_3(k)+3D_2(k)+3 &&(k\ge1).
\end{aligned}
```

Summing yields a cubic upper exponent $1+a$ from the corresponding planar exponent $a\ge0$. [Construction](../SquarePacking/CubePacking/Asymptotics/Shell.lean#L169) · [Waste recurrence](../SquarePacking/CubePacking/Asymptotics/Shell.lean#L184) · [Deletion recurrence](../SquarePacking/CubePacking/Asymptotics/Shell.lean#L194) · [Summation for waste](../SquarePacking/CubePacking/Asymptotics/ShellBounds.lean#L44) · [Summation for deletions](../SquarePacking/CubePacking/Asymptotics/ShellBounds.lean#L94)

**Why the exponent is $11/8$.** The [four-orientation construction](grid-deficiency.md#the-cost-of-shrinking-a-perfectly-tiled-square) achieves [Ryu’s planar bound](https://doi.org/10.5281/zenodo.23278927) $D_2(j)=O(j^{3/8})$. For $1\le j<k$, the cost of each shell is at most a constant times $k^{3/8}$. Summing over the $k-1$ shells gives

```math
D_3(k)\le D_3(1)+3\sum_{j=1}^{k-1}\bigl(D_2(j)+1\bigr)=O(k^{11/8}).
```

Since $c_3=D_3(k)-1$, this gives $c_3=O(k^{11/8})$. The [Lean proof](../SquarePacking/CubePacking/Asymptotics/DeletionUpper.lean#L20) applies the [shell theorem](../SquarePacking/CubePacking/Asymptotics/ShellBounds.lean#L145) to the upper half of the [two-sided planar theorem](../SquarePacking/Deficiency/Asymptotics.lean#L33). It needs no external inputs.

**Earlier staircase bound.** Evan Daniel’s formalization of [Ryu’s planar staircase](https://evand.github.io/square-packing/k2c/) supplies $a=2/5$. A [separate Lean proof](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L73) gives $c_3=O(k^{7/5})$. Both deletion bounds improve the exponent in [Karimi’s $O(k^{3/2})$ construction](https://www.preprints.org/manuscript/202611.0598).

**Wasted volume.** The planar waste exponent $3/5$ of [Bui](https://arxiv.org/abs/2508.04603v2) and [McClenagan](https://arxiv.org/abs/2602.01484) gives $W_3(L)=O(L^{8/5})$ by shells. The direct construction above improves this to $O(L^{3/2})$.

## A lower bound from the planar coefficient

How many deletions are necessary before a smaller cube can work? The [one-plane estimate](#packing-cubes-in-three-dimensions) compares the two first deletion counts directly.

```math
D_3(k)>\frac{39}{28}D_2(k)-\frac{4913}{2000}.
```

The [planar wall argument](grid-deficiency.md#the-limiting-grid-deficiency) gives a lower limit of at least $C_\ast=64/18^{3/8}$ for $D_2(k)/k^{3/8}$. Divide by $k^{3/8}$ and the constant loss tends to zero. Subtracting one to recover $c_3$ has the same negligible cost.

```math
\boxed{\liminf_{k\to\infty}\frac{D_3(k)}{k^{3/8}}
=\liminf_{k\to\infty}\frac{c_3^\ast(k)}{k^{3/8}}
\ge\frac{39}{28}\,C_\ast=30.1550019\ldots}
```

For example, every sufficiently large grid still requires side $k$ after $\lfloor30k^{3/8}\rfloor$ cubes are removed. The bound leaves the true growth rate open. The ratio could even tend to infinity.

**Verification.** The [Lean proof](../SquarePacking/CubePacking/Asymptotics/DeletionLower.lean#L53) uses the [planar lower bound](../SquarePacking/Deficiency/WallSequence.lean#L66) and the [one-plane check](verification.md#finite-transfers-from-the-plane). It works for [every smaller coefficient](../SquarePacking/CubePacking/Asymptotics/DeletionLower.lean#L24) and needs neither Hosono’s upper estimate nor the analytic hypotheses below. [Corollary 3 and proof](../papers/from-square-packing-to-cube-packing.pdf#page=2)

## Lower bounds in the working manuscript

The results above are independent of the following arguments. The [manuscript](../papers/asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.pdf) proposes analytic estimates for packings with small gaps. Lean verifies several geometric steps and the conclusions **given the indicated analytic hypotheses**.

### Phase transport at nonintegral sides

Under the boundary phase estimate of Section 5, Theorem 1.3 gives

```math
W_3(L)\gtrsim L^{3/2}\,\mathrm{dist}(L,\mathbb Z)\qquad (L\ge1).
```

A period-one phase passes through the packing. On opposite exterior faces its integrated difference is $L^2(e^{2\pi iL}-1)$. Let $w=L^3-n$ be the waste of a particular packing. The hypothesis bounds the magnitude of that difference by $A(w/\tau+L\tau w)$ for every packing and every $0<\tau\le\tau_0$, with fixed $A,\tau_0>0$. Taking $\tau=\tau_0 L^{-1/2}$ gives the lower bound. [Exterior grid](../SquarePacking/CubePacking/Asymptotics/Exterior.lean) · [Transport in a tile](../SquarePacking/CubePacking/Asymptotics/TilePhase.lean) · [CubicPhaseBalance](../SquarePacking/CubePacking/Asymptotics/PhaseBound.lean#L18) · [Optimization](../SquarePacking/CubePacking/Asymptotics/PhaseBound.lean#L58)

With that estimate, the direct construction would give $W_3(k+r)=\Theta_r(k^{3/2})$ for every fixed $0<r<1$, including $r=1/2$. The lower constant can deteriorate near an integer. [From the lower bound](../SquarePacking/CubePacking/CubicWaste.lean#L114) · [From phase balance](../SquarePacking/CubePacking/CubicWaste.lean#L151) · [Half-integers](../SquarePacking/CubePacking/CubicWaste.lean#L158)

### Local conservation and the deletion count

For an odd Lipschitz weight $\psi$ and a tile with orthonormal axes $v_1,v_2,v_3$, set $F_\psi=\sum_j\psi(v_j)v_j$ on the tile and zero in gaps. Its normal component on a face depends only on the face normal. The proposed local conservation theorem bounds the tested flux $\left|\int F_\psi\cdot\nabla\chi\right|$ by a constant times the waste in a larger neighbourhood, with factors for the norms of $\psi$ and the test function $\chi$.

One angular weight and one fixed smoothing kernel would suffice for a linear bound $D_3(k)\gtrsim k$. The kernel has mass one and support in $[-2,2]^3$. The surrounding window has radius six in the maximum norm. Compactness gives a uniform $\delta(\varepsilon)$ such that waste below $\delta$ in that window makes the absolute smoothed divergence smaller than $\varepsilon$. The missing step at multiple-face junctions is a **linear rate**, with $\delta$ proportional to $\varepsilon$. Combined with the planar staircase this would give $c_3/c_2\gtrsim k^{3/5}$ and hence divergence. [Window criterion](../SquarePacking/CubePacking/Asymptotics/WindowCriterion.lean#L57) · [Angular first moment](../SquarePacking/CubePacking/Asymptotics/AngularMoment.lean) · [Chord count](../SquarePacking/CubePacking/Asymptotics/ChordCount.lean#L104) · [Conditional growth](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L112)

For $n$ cubes packed strictly below integer side $k$, put $D=k^3-n$ and $\delta=k^{-7/12}$. Theorem 1.2 assumes the selected-line counting estimate of Section 7 at this scale, uniformly over the packings for every sufficiently large $k$. Its proposed derivation uses the phase count and angular energy estimates to bound the chord costs on the selected lines. Lean deduces $c_3\gtrsim k^{13/12}$ from the resulting inequality. [Counting hypothesis](../SquarePacking/CubePacking/Asymptotics/CountingBounds.lean#L22) · [Lean deduction](../SquarePacking/CubePacking/Asymptotics/CountingBounds.lean#L111)

Section 8 uses a separate counting estimate to obtain at least order $k^{7/6}$ deletions for locally axial packings. Both counts use Serre’s compensated-integrability inequality in the angular energy argument. The unrestricted exponent would imply $c_3/c_2\gtrsim k^{41/60}$ with the planar exponent $2/5$, or $k^{17/24}$ with Ryu’s $3/8$. [Serre’s inequality](https://doi.org/10.1016/j.matpur.2018.06.025) · [General comparison of powers](../SquarePacking/CubePacking/Asymptotics/Consequences.lean#L49)

## Further draft bounds

The following proposals are **unreviewed** and have no Lean proofs here. The upper construction and the analytic lower bound are independent.

### Compression just below an integer

A change of scale in the tilted rows proposes, uniformly for large $k$ and $0<\delta\le1$,

```math
W_3(k-\delta)\lesssim
\max\lbrace k^{14/11},\,k^{3/2}\delta^{5/16}\rbrace.
```

The two costs agree at $\delta=k^{-8/11}$. Taking the left limit would give $D_3(k)=O(k^{14/11})$. The construction chooses $p=\min(k^{1/11},\delta^{-1/8})$ and $\lambda=k/p^{11}$. It packs long prisms with integral bases and then narrows the end pieces. The uniform estimates in $\lambda$, integer cuts and thin ends still need review. [Higher-dimensional extension](hypercube-packing.md#comparable-boxes-and-compression-near-an-integer)

### Truncated primitives and the lower bound

Assuming the **full local conservation estimate** of Section 3 and using Serre’s inequality, a separate draft proposes

```math
W_3(L)\gtrsim k^{8/7}\qquad(k-\tfrac12\le L<k)
```

for large integers $k$. The same lower order is proposed for a rectangular container with one side in this interval and the other two in $[k/2,2k]$. In particular, even shortening a single side of a full cubic grid would require $\Omega(k^{8/7})$ deletions. For a cube with locally axial tiles the proposed lower exponent is $5/4$. Ryu’s planar upper bound together with the unrestricted estimate would imply $c_3/c_2\gtrsim k^{43/56}$.

The draft tests a flux measuring inclination against a truncated primitive of a transverse flux carrying the grid phase. This develops earlier arguments at exponents $11/10$ and $9/8$. It needs control of the exceptional sets of lines and of the cutoff in rectangular boxes, in addition to local conservation. The fixed-kernel estimate sufficient for a linear deletion bound would leave these steps open.

## Packing cubes in three dimensions

For every integer $k\ge2$, counting near all six faces gives

```math
c_3\ge\left\lfloor\frac{75c_2+44}{62}\right\rfloor,
\qquad
14000(c_3+1)+34391>19500(c_2+1).
```

Either bound can be stronger after rounding. At $c_2=3$ the first requires $c_3\ge4$ and the second only $c_3\ge3$. At $c_2=15$ the first gives $c_3\ge18$ and the second $c_3\ge19$. [Half-strip bound](../SquarePacking/CubePacking/SixFace.lean#L60) · [One-plane bound](../SquarePacking/CubePacking/SixFace.lean#L65) · [Maximum of both integer bounds](../SquarePacking/CubePacking/SixFace.lean#L89)

**A uniform factor.** For $c_2\ge2$ the [half-strip bound](../SquarePacking/CubePacking/SixFace.lean#L138) gives $c_3\ge\lceil7c_2/6\rceil$. For $2\le c_2\le6$ this is $c_2+1$. For $c_2\ge7$, the quantity before rounding exceeds $7c_2/6$ by $(4c_2+66)/93>1$. Both numerical inequalities allow $c_2=6$ and $c_3=7$, so by themselves they give no larger uniform factor. The [planar result $K(2)=2$](grid-deficiency.md#fixed-deletion-thresholds) supplies $c_2\ge2$ for all $k\ge2$.

**One more deletion.** Write $s_d(n)$ for the least side that holds $n$ tiles. For $2\le j\le k^2$ the finite implication is

```math
s_2(k^2-j)=k\quad\Longrightarrow\quad s_3(k^3-j-1)=k.
```

The Lean proof uses the half-strip cover. Applications also need the corresponding planar equality. [Strict improvement](../SquarePacking/CubePacking/SixFace.lean#L70) · [Transfer for any such $j$](../SquarePacking/CubePacking/SixFace.lean#L76) · [Four cubic deletions](../SquarePacking/CubePacking/SixFace.lean#L83)

### Seven deletions from a cubic grid

For every integer $k\ge5$, seven deletions still leave enough unit cubes to require the original side length.

```math
s_3(k^3-7)=k,\qquad c_3^\ast(k)\ge7,\qquad D_3(k)\ge8.
```

For **$k\ge9$** apply the transfer with $j=6$ to the [six-deletion square bound](finite-square-packing.md#six-deletions-from-a-square-grid). In particular $s(75)=9$ gives $s_3(722)=9$. This endpoint needs only the side-nine certificate and the half-strip cover.

For **$5\le k\le8$** the [weighted-plane proof](finite-cube-packing.md#weighted-parallel-planes) gives the same conclusion. Its first counts are $118,209,335,504$, respectively. Each is at most $k^3-7$. At side four this method starts at 58, one cube above the required 57.

Monotonicity and the full grid now give $s_3(n)=k$ for $k^3-7\le n\le k^3$ throughout the combined range. [Lean proof](../SquarePacking/CubePacking/SevenDeletions.lean) · [Planar paper](../papers/six-deletions-from-a-square-grid.pdf) · [Square and half-strip checks](verification.md#six-deletions) · [Weighted-plane checks](verification.md#weighted-planes)

<a id="ten-deletions-from-a-cubic-grid"></a>

### Nine, ten and eleven deletions from a cubic grid

At side 11, the planar result $s(114)=11$ gives $c_2\ge7$. The half-strip bound then gives $c_3\ge\lfloor569/62\rfloor=9$. This proves $s_3(1322)=11$, and the same side is optimal through $11^3=1331$ cubes.

The same calculation gains **two deletions** in each of the following ranges. For $2\le j\le k^2$ with $s(k^2-j)=k$, use the [full integer bound](../SquarePacking/CubePacking/SixFace.lean#L98) to obtain

```math
c_3\ge d=\left\lfloor\frac{75j+44}{62}\right\rfloor,
\qquad D_3(k)\ge d+1,
\qquad s_3(n)=k\quad(k^3-d\le n\le k^3).
```

| Grid sides | Planar deletions $j$ | Cubic deletions $d$ | First cube interval | Lean proof for the full range |
| --- | ---: | ---: | --- | --- |
| $k\ge11$ | [7](finite-square-packing.md#seven-deletions-from-a-square-grid) | $\lfloor569/62\rfloor=9$ | $1322\le n\le1331$ | [Interval](../SquarePacking/CubePacking/NineDeletions.lean#L26) · [Deletion cost](../SquarePacking/CubePacking/NineDeletions.lean#L33) |
| $k\ge16$ | [8](finite-square-packing.md#combined-range) | $\lfloor644/62\rfloor=10$ | $4086\le n\le4096$ | [Interval](../SquarePacking/CubePacking/TenDeletions.lean#L39) · [Deletion cost](../SquarePacking/CubePacking/TenDeletions.lean#L48) |
| $k\ge32$ | [9](grid-deficiency.md#guarantees-for-larger-grids) | $\lfloor719/62\rfloor=11$ | $32757\le n\le32768$ | [Interval](../SquarePacking/CubePacking/ElevenDeletions.lean#L23) · [Deletion cost](../SquarePacking/CubePacking/ElevenDeletions.lean#L30) |

**Verification.** At a single side the proof needs the corresponding planar equality and the [half-strip check](verification.md#finite-transfers-from-the-plane). The [seven-deletion proof](../SquarePacking/Finite/SevenDeletions.lean#L77) combines the local cases at 11–14 with de Winter’s results at 15–18 and Vachharajani’s from 19. The [eight-deletion proof](../SquarePacking/Finite/EightDeletions.lean#L170) uses local cases at 17–21 and [cited results](finite-square-packing.md#combined-range) at 16 and from 22. For nine planar deletions, Lean takes [asa.jp’s theorem from side 32](https://github.com/asa20261224/squares-k2-minus-9/tree/fe374ed5898eb224bfd5237345328c46210ced64) as an explicit input.

### How the six faces enter the proof

Cut the container with a plane at distance $17/20$ from a wall. Each tile whose section contains a unit square contributes one square to a planar packing on the plane. A local inequality bounds the volume of each tile in the wall layer using its section area and whether it contributes such a square. For layer depths $1/2$ and $17/20$, the [six-face program](../verification/external/six-face/README.md) checks 2,044 and 10,408 terminal boxes, respectively. Lean proves that acceptance implies the wall inequalities in every orientation. [Local inequalities](../SquarePacking/CubePacking/SixFace.lean#L51) · [Geometric tests](../SquarePacking/CubePacking/SixFace/Soundness.lean#L282) · [Half-strip certificate](../verification/external/six-face/half-strip.txt) · [One-plane certificate](../verification/external/six-face/one-plane.txt)

Sum over the six walls. An uncovered point lies in at most two layers unless it belongs to one of the eight corner cubes. At layer depth $s$, those corners have total volume $8s^3$. This limits how much wasted volume can be counted three times. [Corner count](../SquarePacking/CubePacking/SixFace/Counting.lean#L83) · [Six-face transfer](../SquarePacking/CubePacking/SixFace/Transfer.lean#L161)

The [two-face argument](../SquarePacking/CubePacking/Transfer.lean#L24) gives $c_3\ge1+\lfloor 2c_2/3\rfloor$. Its geometry also yields the real-side comparison [$W_3(L)\ge W_2(L)/3$](../SquarePacking/CubePacking/WastedVolume.lean#L103) for every $L\ge1$. In particular the [planar half-integer bound](square-packing.md) gives $W_3(k+1/2)\gtrsim k^{3/5}$. The [general dimension theorem](../SquarePacking/HypercubePacking.lean#L170) gives $c_3\gtrsim k^{3/8}$ and [eventually $s_3(k^3-j)=k$](../SquarePacking/HypercubePacking.lean#L180) for each fixed $j\ge0$.

The [two-face checker](../verification/external/two-face/README.md) evaluates the square-or-score alternative on 9,472 terminal boxes. For the [cap estimate](../SquarePacking/CubePacking/Sections/WallSections.lean#L241), start at the central section. Its area is at least one and the cap there has volume one half. The ordered section profile propagates this bound on the ratio of volume to area toward the wall. [Reflection](../SquarePacking/CubePacking/Transfer/CapCompensation.lean) gives the opposite cap. The [two transfer proofs](lean.md#following-the-two-cube-transfers) can be checked separately.

```sh
lake build SquarePacking.CubePacking.Transfer SquarePacking.CubePacking.WastedVolume
lake exe checkTwoFace
lake build SquarePacking.CubePacking.SixFace
lake exe checkSixFace
```

<a name="the-earlier-planar-transfer-at-side-three"></a>

### What the transfer gives at side three

![Six squares in a 3-by-3 grid become cubes. Two full layers of nine slide underneath, giving 24 cubes in a box of side three.](assets/square-to-cube.gif)

The animation constructs an upper bound for 24 cubes. For the lower bound, [Kearney and Shiu](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v9i1r14) proved $s_2(6)=3$. This gives $c_2^{\ast}(3)\ge3$, so the half-strip bound gives $c_3^{\ast}(3)\ge4$. Even **23** cubes require side three.

Likewise, Bentz’s $s_2(13)=4$ gives $s_3(60)=4$. For $s_3(k^3-4)=k$ the planar inputs come from Kearney and Shiu for $k=3$, Bentz for $k=4,5$, and the Square Packing Atlas proof for $k\ge6$ with Hiroaki Hosono’s Lean verification of the covering certificate. These inputs are external to this repository. [Planar cases and references](https://evand.github.io/square-packing/k2m3/) · [External Lean certificate](https://github.com/evand/square-packing/blob/main/lean/VALID7.md)

At $k=2$, the [middle-section bound](../SquarePacking/HypercubePacking/MiddleSection.lean#L193) already gives $s_3(5)=2$, as does [Hosono’s two-cube theorem](https://github.com/wand125/square-packing/blob/main/problems/cubes-n-dim/spectral/README.md). At side three the proposed computer-assisted proof for 16–27 cubes uses marked points and local geometry. Its Lean theorem takes explicit geometric inputs, as do the earlier arguments for 17 and 18. The weighted marks for 19 use a separate orientation check. The 21-point cover for 22 is fully verified in Lean. [16-cube argument](finite-cube-packing.md#sixteen-cubes-and-the-common-face) · [Independent side-three results](verification.md#checking-a-side-three-result-on-its-own)

<a name="asymptotic-bounds-in-three-dimensions"></a>

## Lean verification of the cubic asymptotics

Lean proves the [wasted volume upper bound](../SquarePacking/CubePacking/CubicWaste.lean#L87) and the [deletion upper bound](../SquarePacking/CubePacking/Asymptotics/DeletionUpper.lean#L20) unconditionally. The [lower limit](#a-lower-bound-from-the-planar-coefficient) uses a finite orientation check. The table covers the analytic lower bounds, where the final counting estimates remain explicit hypotheses.

| Step | What Lean verifies |
| --- | --- |
| Junctions in an exact tiling | At most two frames meet in a tiled neighbourhood. If there are two, they share an axis and occupy opposite tangent half-spaces. Every odd face-normal flux cancels on tests supported in a region of zero waste. [Classification](../SquarePacking/CubePacking/Asymptotics/ConservationLimits.lean#L163) · [Exact cancellation](../SquarePacking/CubePacking/Asymptotics/ExactConservation.lean#L202) |
| Small positive waste | The small-waste limit is uniform over packings and locations, including the container walls. At a regular limiting face contact the tested flux is linear in the nearby waste, uniformly for normalized weights and tests. [Uniform estimate](../SquarePacking/CubePacking/Asymptotics/LocalAngularLimit.lean#L99) · [Face matching](../SquarePacking/CubePacking/Asymptotics/FaceContact.lean#L279) · [Linear bound](../SquarePacking/CubePacking/Asymptotics/FaceConservation.lean#L205) |
| One limiting frame | On a square of four octant labels, the product of the two transverse tilts is bounded by the sum of the four face-normal mismatches. A straight-sided uncovered gap of length $2r$ and slope difference at least $t$ has area at least $2r^2t$. Integration controls the measure of the exposed heights. [Tilt product](../SquarePacking/CubePacking/Asymptotics/FaceContact.lean#L366) · [Sectional area](../SquarePacking/CubePacking/Asymptotics/MixedSliceGeometry.lean#L99) · [Volume](../SquarePacking/CubePacking/Asymptotics/MixedSliceGeometry.lean#L154) |
| Two limiting frames | The positive-area overlaps of the two transverse quadrant partitions form a connected graph. Where the corresponding relative face interiors meet, the separating normals agree up to a constant times the waste in one surrounding ball. [Connectedness](../SquarePacking/CubePacking/Asymptotics/TwoFrameContacts.lean#L134) · [Propagation](../SquarePacking/CubePacking/Asymptotics/TwoFrameContacts.lean#L192) |
| Complete chords | Let $a$ be the largest absolute coordinate of the vertical in the tile frame, with $b,c$ the other absolute coordinates. The projected area of chords crossing the corresponding opposite faces is $a(1-b/a)(1-c/a)$. Lean also bounds the partial-chord volume and excess length of complete chords. [Projection](../SquarePacking/CubePacking/Asymptotics/CompleteChords.lean#L249) · [Costs](../SquarePacking/CubePacking/Asymptotics/CompleteChords.lean#L261) |
| Selected lines | At most $k-1$ complete chords meet each vertical line of a strict packing. Two transverse sets of length at least $3k/4$ give selected area at least $k^2/16$ after intersection with the middle halves. The area is bounded by the integer-box waste plus partial-chord and excess-length costs. [Area](../SquarePacking/CubePacking/Asymptotics/SelectedChords.lean#L70) · [Counting inequality](../SquarePacking/CubePacking/Asymptotics/SelectedChords.lean#L188) |
| Tensor and counting estimates | Lean verifies positivity, the determinant formula and the vanishing of certain mixed entries for locally axial tiles. It derives the deletion exponents $13/12$ and $7/6$ assuming **CubicCountingEstimate** and **AxialCountingEstimate**, respectively. [Tile tensor](../SquarePacking/CubePacking/Asymptotics/NormalTensor.lean) · [Hypotheses](../SquarePacking/CubePacking/Asymptotics/CountingBounds.lean#L22) · [Implications](../SquarePacking/CubePacking/Asymptotics/CountingBounds.lean#L111) |
