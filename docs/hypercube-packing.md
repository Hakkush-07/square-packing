# Hypercube packing

[All results](../README.md#results) · [Notation](notation.md) · [Cubic asymptotics](cubic-asymptotics.md) · [Unavoidable sets](unavoidable-sets.md) · [Verification](verification.md)

**Removing one tile never lets an integer grid shrink in dimension two or higher.** If $s_d(n)$ is the least side needed for $n$ unit $d$-cubes, then

```math
s_d(k^d-1)=k \qquad (d,k\ge2).
```

Tiles may rotate independently and touch at their boundaries. Write $P_d(L)$ for the largest number of tiles that fit at side $L$ and $W_d(L)=L^d-P_d(L)$ for the minimum waste. The first number of deletions that permits a **strictly smaller** container is $D_d(k)=c_d^{\ast}(k)+1$. [Packing model](../SquarePacking/HypercubePacking/Basic.lean) · [Deletion threshold](../SquarePacking/HypercubePacking/Deficiency.lean#L36)

| Question | Result | Proof |
| --- | --- | --- |
| [How many tiles force side two?](#packing-hypercubes-in-arbitrary-dimension) | $s_d(\lceil(1+\sqrt2)2^{d-2}\rceil)=2$ for $d\ge2$. | Lean |
| [What transfers from the plane?](#transfer-from-square-packing) | For fixed $d\ge2$, $W_d(L)\ge C_dW_2(L)$ for $L\ge1$ and $D_d(k)\ge C_dD_2(k)$ for $k\ge2$, with the same $C_d>0$. | Lean |
| [Can two tiles fit at side 1.52?](#a-common-ball-in-every-dimension) | Every tile covers a common ball of radius $0.24$ at this side, in every positive dimension. | Lean |
| [Do two tiles require side two?](#two-cubes-through-dimension-seven) | $s_d(2)=2$ through dimension seven. | Computer-assisted, with two explicit inputs to Lean |
| [What happens as dimension grows?](#growth-as-the-dimension-increases) | The $d$-th roots of the optimal counts converge, both at fixed side and strictly below an integer. | Lean for existence and the side-two criterion. Sharper estimates are drafts. |

The [paper on hypercube packing](../papers/from-square-packing-to-hypercube-packing.pdf) covers one deletion and the transfer from the plane. [LaTeX source](../papers/from-square-packing-to-hypercube-packing.tex) · [Lean theorems](../SquarePacking/HypercubePacking.lean) · [Building the proofs](verification.md#lean-proofs)

## Packing hypercubes in arbitrary dimension

Start with a packing at a side strictly below $k$. By [slightly spreading the centres](../SquarePacking/HypercubePacking/Separation.lean), we can make even the closed tiles disjoint while keeping the side strictly below $k$.

View the packing inside $[0,k]^d$. For $k\ge3$, count the volume of a tile between the planes at heights $1$ and $k-1$, and add half the area of each of its two sections there. A tile centred in the strip scores at least one. A tile centred in a boundary layer scores at least half. A separate plane at distance $7/8$ from the nearer wall cuts that tile in a section of area at least one. In a strictly smaller box each boundary layer therefore accounts for at most $k^{d-1}-1$ tiles. The total strip score is less than $(k-1)k^{d-1}$. Adding half a unit per boundary tile bounds the number of tiles by

```math
n<(k-1)k^{d-1}+2\cdot\tfrac12(k^{d-1}-1)=k^d-1.
```

The regular grid attains side $k$ with one tile removed. [Strip measure](../SquarePacking/HypercubePacking/Strip.lean) · [Height profiles](../SquarePacking/HypercubePacking/HeightSections.lean) · [Boundary estimates](../SquarePacking/HypercubePacking/OneDeletion.lean#L75) · [One deletion](../SquarePacking/HypercubePacking/OneDeletion.lean#L100)

At $k=2$ the two strip boundaries coincide. Every contained tile meets the middle plane in a section of $(d-1)$-dimensional volume at least $2/(1+\sqrt2)$. The separated sections have total area strictly less than $2^{d-1}$. Thus for $d\ge2$,

```math
n_d=\left\lceil(1+\sqrt2)2^{d-2}\right\rceil,\qquad
s_d(n_d)=2,\qquad c_d^{\ast}(2)\ge 2^d-n_d.
```

For example, this argument already gives $s_3(5)=2$. [Near-central sections](../SquarePacking/HypercubePacking/NearCentral.lean) · [Middle section](../SquarePacking/HypercubePacking/MiddleSection.lean#L126) · [Deletion bound](../SquarePacking/HypercubePacking/MiddleSection.lean#L179) · [Exact side](../SquarePacking/HypercubePacking/MiddleSection.lean#L193)

## Transfer from square packing

For every fixed dimension $d\ge2$ there are positive constants $C_d$ and $a_d$ such that

```math
\begin{aligned}
W_d(L)&\ge C_dW_2(L) &&(L\ge1),\\
D_d(k)&\ge C_dD_2(k) &&(k\ge2),\\
c_d^{\ast}(k)&\ge 1+\lfloor a_dc_2^{\ast}(k)\rfloor &&(k\ge2).
\end{aligned}
```

Take a two-dimensional slice near a square face of the container. Nearly aligned tiles supply unit squares in the slice. The waste near the walls controls the excess area of the other sections. This gives the first inequality. The second follows by approaching an integer from below, since $\lim_{L\uparrow k}W_d(L)=D_d(k)$ for $d,k\ge1$. The one-deletion result then supplies the additive one in the third inequality. [Square extraction](../SquarePacking/HypercubePacking/SquareExtraction.lean) · [Wall gap](../SquarePacking/HypercubePacking/WallGap.lean) · [Local estimates](../SquarePacking/HypercubePacking/DimensionTransfer.lean#L19) · [Passage to total waste](../SquarePacking/HypercubePacking/FaceTransfer.lean#L176) · [Left limit](../SquarePacking/HypercubePacking/Deficiency.lean#L141)

Lean proves the [waste](../SquarePacking/HypercubePacking.lean#L110), [deficiency](../SquarePacking/HypercubePacking.lean#L119) and [deletion threshold](../SquarePacking/HypercubePacking.lean#L133) comparisons with [the choice $a_d=C_d/2$](../SquarePacking/HypercubePacking.lean#L70). The general results are unconditional. In the plane one may take [$C_2=1$](../SquarePacking/HypercubePacking/Plane.lean#L138). The [two-face orientation check](../verification/external/two-face/README.md) gives [$C_3=1/3$](../SquarePacking/HypercubePacking.lean#L47) and [$a_3=2/3$](../SquarePacking/HypercubePacking.lean#L39).

**Keeping the additive one in dimension three.** The [six-face comparison](cubic-asymptotics.md#packing-cubes-in-three-dimensions) gives $c_3^\ast(k)\ge\lceil7c_2^\ast(k)/6\rceil$ using the half-strip check and [two planar deletions](grid-deficiency.md#fixed-deletion-thresholds). For any $0<a<7/6$ the right side is strictly larger than $a c_2^\ast(k)$. Thus [every such $a$ works as $a_3$](../SquarePacking/CubePacking/SixFace.lean#L148), including $a_3=1$. At $a=7/6$ the extra one can fail in the arithmetic comparison when $c_2^\ast(k)=6$.

The [planar estimates](square-packing.md) now imply, for fixed $d\ge2$ as $k\to\infty$,

```math
W_d(k+\tfrac12)\gtrsim_d k^{3/5},\qquad
c_d^{\ast}(k)\gtrsim_d k^{3/8},\qquad
W_d(k-\delta)\gtrsim_d k^{3/8}\quad (0<\delta\le\tfrac12).
```

The last constant is uniform in $\delta$. For every fixed integer $j\ge0$, eventually $s_d(k^d-j)=k$. [Half-integer bound](../SquarePacking/HypercubePacking.lean#L141) · [Deletion growth](../SquarePacking/HypercubePacking.lean#L170) · [Uniform bound below an integer](../SquarePacking/HypercubePacking.lean#L193) · [Fixed deletions](../SquarePacking/HypercubePacking.lean#L180)

## A common ball in every dimension

**Lean.** For every $d\ge1$ and $1\le L\le38/25$, every unit hypercube in the container contains the closed Euclidean ball of radius $1-L/2$ about the container centre. In particular

```math
P_d(L)=1 \quad(1\le L\le38/25),\qquad \inf_{d\ge1}s_d(2)\ge38/25.
```

At $L=1.52$ the ball has radius $0.24$, so two tiles would overlap in their interiors. The radius is sharp at each stated side. An aligned unit cube placed in a corner has a face exactly $1-L/2$ from the container centre. Whether the same guarantee extends past $38/25$ is a separate question. [Common ball](../SquarePacking/HypercubePacking/CommonBall.lean#L72) · [Sharp radius](../SquarePacking/HypercubePacking/CommonBall.lean#L98) · [Exact count](../SquarePacking/HypercubePacking/CommonBall.lean#L136) · [Two tiles](../SquarePacking/HypercubePacking/CommonBall.lean#L150) · [Uniform bound](../SquarePacking/HypercubePacking/CommonBall.lean#L156)

The proof uses [Hosono’s centre criterion](https://github.com/wand125/square-packing/tree/7c3e68ec3fa770afd5f46cc501802ea65af34321/problems/cubes-n-dim/spectral). Write $U$ for a tile’s orientation matrix and $w_i=\sum_j |U_{ij}|$ for its width along coordinate $i$. The walls bound its displacement from the centre along that coordinate by $(L-w_i)/2$. For each intrinsic axis $j$ the key inequality is

```math
\sum_i |U_{ij}|(L-w_i)\le L-1.
```

Reflect rows to make column $j$ nonnegative. When two opposite-sign entries in another column have absolute values summing to more than $25/19$, orthogonality forces a large same-sign pair in a second column. The saving there covers the excess in the first. Distinct exceptional columns use distinct compensating columns, so the estimates can be summed. [Row estimates](../SquarePacking/HypercubePacking/CommonBall/Rows.lean#L123) · [Compensating column](../SquarePacking/HypercubePacking/CommonBall/Companion.lean#L177) · [Summation](../SquarePacking/HypercubePacking/CommonBall/Columns.lean#L224) · [Width inequality](../SquarePacking/HypercubePacking/CommonBall/Columns.lean#L250)

## Two cubes through dimension seven

```math
s_7(2)=2,\qquad s_d(n)=2\quad (1\le d\le7,\;2\le n\le 2^d).
```

**Computer-assisted.** Even two independently rotated unit hypercubes need the full side of a grid of 128 in dimension seven. The argument extends [H. Hosono’s method through dimension six](https://github.com/wand125/square-packing/tree/7c3e68ec3fa770afd5f46cc501802ea65af34321/problems/cubes-n-dim/spectral). It checks the whole range together, independently of the earlier computations.

At side two, every closed tile contains the centre of the box. Touching there is allowed. At any strictly smaller side the centre lies in the interior of every tile, so two tiles would overlap. The grid supplies the reverse inequality. [Centre theorem](../SquarePacking/HypercubePacking/Seven.lean#L25) · [Full interval](../SquarePacking/HypercubePacking/Seven.lean#L32) · [Two cubes in dimension seven](../SquarePacking/HypercubePacking/Seven.lean#L39)

Use the [same column criterion](../SquarePacking/HypercubePacking/CenterCriterion.lean#L25) at $L=2$. An entry of squared magnitude above $5/6$ lets us reduce the dimension. Otherwise pad to seven coordinates with zeros. The sorted squared entries form a point in a simplex. A spectral estimate and a quadratic estimate control complementary parts of the simplex.

Lean proves the [induction](../SquarePacking/HypercubePacking/Seven/Induction.lean), the [two column bounds](../SquarePacking/HypercubePacking/Seven/Columns.lean) and the [interpolation from vertices](../SquarePacking/HypercubePacking/Seven/Simplex/Interpolation.lean). The [C++ programs](../verification/external/dimension-seven/README.md) check an [interval cover](../SquarePacking/HypercubePacking/Seven/AllocationCover.lean) and a [simplex cover](../SquarePacking/HypercubePacking/Seven/SimplexCover.lean). Those covers are explicit hypotheses in Lean. The dimension-free ball theorem uses neither computation. [Arithmetic and rounding](../verification/external/dimension-seven/arithmetic.md)

**Unreviewed draft.** The written argument also proposes a spectral inequality for any $d\ge2$. Write $U=[x\quad Y]$ with $x\ge0$, set $p_i=x_i^2$, and let $R$ be the sum of the smallest $\binom{d}{2}-(d-1)$ products $p_i p_j$ with $i<j$. The proposed bound is

```math
\sum_{i,j}x_i|Y_{ij}|\ge
\sqrt2\,\mathrm{tr}\,\sqrt{\mathrm{diag}(p)-pp^{\mathsf T}}+R.
```

The [Lean pairing argument](../SquarePacking/HypercubePacking/Seven/Spectral/Pairing.lean) gives the scalar estimate needed in dimension seven.

## Growth as the dimension increases

**Lean.** Hold the side fixed and let $d$ grow. For an integer $k\ge2$, write $P_d(k^-)=k^d-D_d(k)$ for the largest count that fits at some side strictly below $k$. Then

```math
\lambda_k=\lim_{d\to\infty}P_d(k^-)^{1/d}
=\sup_{d\ge1}P_d(k^-)^{1/d}\in[1,k].
```

Products multiply counts. For two strict packings use the larger of their two sides, which is still below $k$. Supermultiplicativity and Fekete’s lemma give the limit. For fixed real $L\ge1$, the roots $P_d(L)^{1/d}$ likewise converge to their supremum in $[1,L]$. The distinction matters at integer sides, where $P_d(k)=k^d$ exactly. [Product packings](../SquarePacking/HypercubePacking/Product.lean) · [Strict counts](../SquarePacking/HypercubePacking/DimensionLimit.lean#L90) · [Real sides](../SquarePacking/HypercubePacking/DimensionLimit.lean#L128)

At side two, [$\lambda_2=1$ if and only if $s_d(2)=2$ for every positive dimension](../SquarePacking/HypercubePacking/DimensionLimit.lean#L104). A single dimension admitting two tiles below side two would give $\lambda_2>1$ by taking products.

### How much of a grid survives compression?

**Unreviewed draft.** A simultaneous-section argument proposes, for all $d\ge1$ and each fixed integer $k\ge2$,

```math
P_d(2^-)\le 2^d e^{-d/500},\qquad
P_d(k^-)\le k^d e^{-\eta_k\sqrt d}\quad(\eta_k>0),\qquad
\liminf_{d\to\infty}\frac{\log(k^d/P_d(k^-))}{\sqrt d}\ge\frac1{800k^4}.
```

These would imply $c_d^{\ast}(k)/k^d\to1$ for each fixed $k$, and $\lambda_2\le2e^{-1/500}<2$. The $\sqrt d$ decay alone allows $\lambda_k=k$. The argument selects many coordinate directions and averages over simultaneous sections. The selection and concentration estimates still require review.

For every fixed **nonintegral** $L>1$, the draft also proposes $\lim_{d\to\infty}P_d(L)^{1/d}<L$. Here the side $L$ itself is allowed. The argument studies the one-coordinate distributions that equality would force and the interval of length $L-\lfloor L\rfloor$ left after removing whole units. These strict improvements go beyond the limit-existence theorems in Lean.

## Further constructions and a section obstruction

### Comparable boxes and compression near an integer

**Unreviewed drafts.** The [three-dimensional box construction](cubic-asymptotics.md#wasted-volume-at-real-side-lengths) suggests an upper bound $O_d(N^{d-3/2})$ for the waste in every box with side lengths in $[N,2N]$, for fixed $d\ge3$. Lean covers $d=3$. In higher dimensions the proposed proof extrudes through integer lengths and inducts on the number $f$ of nonintegral lengths. After normalization the dyadic recurrence has multiplier $2^{3/2-f}<1$ for $f\ge2$.

The [two-scale construction in dimension three](cubic-asymptotics.md#compression-just-below-an-integer) would give, for fixed $d\ge3$, large $k$ and all $0<\delta\le1$,

```math
W_d(k-\delta)\lesssim_d
\max\lbrace k^{d-19/11},\,k^{d-3/2}\delta^{5/16}\rbrace,\qquad
D_d(k)=O_d(k^{d-19/11}).
```

The extension partitions each coordinate into a long integral interval and a shorter interval. Pieces with two short factors need a separate four-dimensional estimate. An independent product argument using [Ryu’s planar construction](https://doi.org/10.5281/zenodo.23278927) proposes, for each fixed $d\ge2$, the bound $\limsup_{k\to\infty}D_d(k)/k^{d-13/8}\le(d/2)C$, with $C=(32/3)2^{5/8}6^{1/4}$.

### Can a hyperplane section contain a full unit cube?

**Unreviewed draft.** For $d\ge4$, put $m=d-1$ and let $g=(\sqrt{1-m\varepsilon^2},\varepsilon,\ldots,\varepsilon)$. For sufficiently small $\varepsilon>0$, the proposed result says that no section of a unit $d$-cube perpendicular to $g$ contains a unit $m$-cube. The largest inscribed side over all parallel sections would be

```math
1-\frac{m-2}{2}\varepsilon^2+O_m(\varepsilon^4).
```

For an orthonormal frame $V$ of the section, an inscribed cube of side $\ell$ needs $\ell\sum_j |V_{ij}|\le1$ in every coordinate. These width conditions suffice at the central section. The argument uses $VV^{\mathsf T}=I-gg^{\mathsf T}$ to bound the largest row sum. This obstruction concerns sections of codimension one. The [transfer theorem](#transfer-from-square-packing) extracts two-dimensional squares.
