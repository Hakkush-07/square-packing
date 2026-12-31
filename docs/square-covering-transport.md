# Transport from a wall in a square covering

[Square covering](square-covering.md) · [Precise statement](../SquarePacking/SquareCovering/Rigidity/Transport.lean) · [Full-tile identity](../SquarePacking/SquareCovering/Rigidity/Current.lean) · [Section estimate](../SquarePacking/SquareCovering/Rigidity/Current/Balance.lean)

The goal is to control how much the average tile phase can change between a wall and an interior section. The key is to weight each whole tile before deciding which tile owns an overlap. Lean proves the [transport estimate](../SquarePacking/SquareCovering/Rigidity/TransportBound.lean) for every finite cover and both directions. The [error calculation](../SquarePacking/SquareCovering/Rigidity/Current/Residual.lean) combines the four estimates below.

Fix a finite cover of $[0,L]^2$ with $L\ge1$ and excess $E=n-L^2$. Use coordinates $(x,y)$ with $y$ increasing in the direction of transport. Swapping the coordinates turns the horizontal case into the vertical one. In either case the canonical tile angle $t$ in these coordinates belongs to $[-\pi/4,\pi/4]$. Write $e(y)=\exp(2\pi i y)$ and $\omega=2\pi$.

The [profile paper, §§9–11](../papers/covering-a-square-with-unit-squares.pdf#page=10) uses this estimate to count tiles in each range of tilts. The proof below follows the formalization, including the choice of a constant weight on each whole tile. The [sharp paper, §1](../papers/the-leading-cost-of-covering-a-square.pdf#page=2) uses a different field that keeps the sum over all incident tiles along a moving path.

## The estimate

Let $R\ge4$ be an integer. Average with the [probability kernel](../SquarePacking/SquareCovering/Rigidity/Kernel.lean) at scale $R$, writing this operator as $T$. In section coordinates $`Tf(z)=\int k_R(z-p)f(p)\,dp`$, where $k_R$ is a fixed smooth nonnegative kernel rescaled by $R^{-2}$ and supported in the square of radius $R/2$. Reflection of its argument and interchange of coordinates are understood when passing from the Lean kernel to this convention. In particular $\lVert\nabla k_R\rVert_1\lesssim1/R$.

We construct continuously differentiable $V,G$ and a real coefficient $H$ with $\lvert V\rvert\le1$. On the interior square $(R,L-R)^2$, $V$ must be the average of the [masked tile values](../SquarePacking/SquareCovering/Rigidity/Current/Carrier.lean) assigned by first ownership. The required estimate is

```math
\int_{\mathbb R^2}
\left(2\left|\partial_y V+G\partial_x V+iHV\right|+|\partial_x G|\right)
\lesssim E\sqrt R+E^2/R.
```

We also require $V(x,-2R)=1$ for $R<x<L-R$ and $V(-R,y)=V(L+R,y)=0$. These boundary values let the argument start outside the target, even when some tiles extend beyond its walls.

## The owner field

Give each point of the target to the first closed tile containing it. Use its angle there and angle zero elsewhere. Denote this field by $\phi$ and let $\beta$ be its distance from zero modulo $\pi/2$. Thus $\beta$ is the actual tilt of the owner at each point. The [control function](../SquarePacking/SquareCovering/Lower/Plane.lean) $f$ has integral $O(E)$. The [two projections](../SquarePacking/SquareCovering/Lower/Lines.lean) bound $\beta$ almost everywhere by both the row integral and the column integral of $f$. Multiplying these bounds and using Fubini gives $\int \beta^2\lesssim E^2$.

For a function $b$ of orientation with Lipschitz constant $D$ in the angle metric modulo $\pi/2$, write $b(p)$ for $b(\phi(p))$. We have the [translation estimate](../SquarePacking/SquareCovering/Rigidity/Current/Translations.lean)

```math
\int |b(p+w)-b(p)|\,dp\lesssim D(1+|w|)E.
```

For $|w|\le1$, both labels are available in the disk of radius four about $p$, including the upright exterior label. The defining comparison for $f$ bounds the difference by $Df(p)$. Subdivide a longer translation into $\lceil |w|\rceil$ equal steps and use translation invariance. The same proof works after reflecting the angle when the coordinates are interchanged.

Set $\theta=1/(8\sqrt R)$ and $`M=(1-\beta/\theta)_+`$. Let $\sigma$ be the [periodic signed slope](../SquarePacking/Geometry/SignedSlope.lean) of the owner in the original coordinates. It is 4-Lipschitz in orientation, vanishes at zero and agrees with the tangent for inclinations up to $\pi/16$. Take $\eta=-1$ for vertical transport and $\eta=1$ when the axes are swapped. The [coefficients](../SquarePacking/SquareCovering/Rigidity/Current/Coefficients.lean) are

```math
B=\max\lbrace-4\theta,\min\lbrace4\theta,\eta\sigma\rbrace\rbrace,\qquad
D_0=\sqrt{1+B^2}-1.
```

Where $M>0$ we have $\beta<\theta$, so $|\sigma|\le4\beta<4\theta$. There the coefficients equal $-\tan t$ and $\sec t-1$ in section coordinates. Both vanish outside the target. The Lipschitz constants of $M,B,D_0$ are $O(1/\theta),O(1),O(\theta)$ respectively. The last two estimates also hold for $BM,D_0M$ since $|B|\le4\theta$ and $|D_0|\le16\theta^2$. Moreover $0\le D_0\le B^2\le16\beta^2$, giving the [mass bound](../SquarePacking/SquareCovering/Rigidity/Current/Variation.lean) $\lVert D_0\rVert_1\lesssim E^2$.

## Weight the full tiles before assigning owners

On a whole tile $Q$ with center $c$ and angle $t$, put

```math
a=(-\sin t,\cos t),\quad s=a\cdot(p-c),\quad
P=e(y-s-1/2),\quad d=\cos t\,(P-e(y)).
```

Extend the vector $a(P-e(y))$ by zero outside $Q$. Its normal component vanishes on both end faces because $s=\pm1/2$, and on the other two faces because $a$ is tangent. Its divergence in the weak sense is therefore

```math
-i\omega\,\mathbf{1}_Q\big((1-\cos t)(P-e(y))+e(y)\big).
```

This is [`Current.full_tile`](../SquarePacking/SquareCovering/Rigidity/Current.lean). [Multiply the identity](../SquarePacking/SquareCovering/Rigidity/Current/TileEquation.lean) by the **constant** $`M_Q=(1-|t|/\theta)_+`$ separately on every full tile. This avoids differentiating a discontinuous owner field.

Let $D=M d$ on the owned pieces and zero outside the target $\Omega$. Where $M_Q>0$, the transverse component of the weighted vector is $B D$ on that tile's piece, the longitudinal component is $D$, and the weighted source there is $-i\omega(D_0 D+M e(y))$. Where the weight is zero all three terms vanish.

The [discarded pieces](../SquarePacking/SquareCovering/Rigidity/Current/Discard.lean), counted with their indices, have total area $E$. All components and sources are bounded by absolute constants. Thus the sum of the full-tile identities gives the following weak equation. [Lean applies it directly to the smoothing kernel](../SquarePacking/SquareCovering/Rigidity/Current/OwnerEquation.lean).

```math
\partial_y D+\partial_x(BD)
=-i\omega\big(D_0D+\mathbf{1}_\Omega M e(y)\big)+r_0+\nabla\cdot r_1,
\qquad \lVert r_0\rVert_1+\lVert r_1\rVert_1\lesssim E.
```

In particular, no perimeter estimate on the discarded pieces is needed.

## Restore the background

Use the [background phase](../SquarePacking/SquareCovering/Rigidity/Current/Wall.lean) $`F(x,y)=\mathbf{1}_{[0,L]}(x)e(\min(L,\max(0,y)))`$. Then $`\partial_y F=i\omega\mathbf{1}_\Omega e(y)`$ with no jump across either end. Let $b=M-1$ and define

```math
U=D+MF=D+F+b e(y),\qquad V=TU,\qquad G=TB,\qquad H=\omega D_0.
```

On a tile's piece, $`U=M(\cos t\,P+(1-\cos t)e(y))`$. Thus $|U|\le1$ and $|V|\le1$. Outside the target $U=F$, so the kernel support gives [both boundary conditions](../SquarePacking/SquareCovering/Rigidity/Current/Field.lean). In an interior window all the kernel mass lies on the target, giving exactly `Current.average` in the original physical coordinates.

The background leaves the [cutoff error](../SquarePacking/SquareCovering/Rigidity/Current/Cutoff.lean) $T((\partial_y-i\omega)(b e(y)))$. To bound it, smooth $b$ at unit scale with a fixed smooth probability density supported in the unit ball, obtaining $b_1$. By the translation estimate and the zero integral of the differentiated density,

```math
\lVert b-b_1\rVert_1+\lVert\partial_y b_1\rVert_1\lesssim E/\theta.
```

On $b_1 e(y)$ the oscillation cancels by the product rule. On the difference, move the derivative onto $k_R$. This costs at most $(\omega+\lVert\partial_y k_R\rVert_1)\lVert b-b_1\rVert_1$. Smoothing $r_0+\nabla\cdot r_1$ costs $O(E)$ in the same way. We have proved

```math
\partial_y V+\partial_x T(BD)+i\omega T(D_0D)=r,
\qquad \lVert r\rVert_1\lesssim E/\theta.
```

## Exchange the coefficients with the average

For any bounded measurable $h$ and angle coefficient $b$ of Lipschitz constant $D_b$, the translation estimate implies, for $j=0,1$,

```math
\left\|\nabla^jT(bh)-b\,\nabla^jTh\right\|_1
\lesssim \lVert h\rVert_\infty D_b R^{1-j}E.
```

To [exchange the integrals](../SquarePacking/SquareCovering/Rigidity/Current/Exchange.lean), integrate $|b(z-w)-b(z)|$ first in $z$, then against $|\nabla^j k_R(w)|$ in $w$. Only the kernel is differentiated. Taking $h=1$ gives $\lVert G-B\rVert_1\lesssim RE$ and $\lVert\partial_x G\rVert_1\lesssim E$.

We can [replace $D$ by $U$](../SquarePacking/SquareCovering/Rigidity/Current/Mix.lean) in both smoothed terms.

* The extra transverse term is $\partial_x T(BM e(y))$ because $B=0$ outside. Exchange $BM$ with the average at cost $O(E)$. The remaining derivative $\partial_x Te(y)$ is zero.
* The other term is $T(D_0M e(y))$. Exchanging $D_0M$ costs $O(R\theta E)$. Integration by parts in the axial variable gives $\lVert Te(y)\rVert_\infty\le\lVert\partial_y k_R\rVert_1/\omega$. Hence the remaining product costs $O(E^2/R)$.

Finally exchange $B,D_0$ against $U$ at cost $O(E+R\theta E)$. Replacing $`B\,\partial_x V`$ by $`G\,\partial_x V`$ costs $O(E)$ since $\lVert\partial_x V\rVert_\infty\lesssim1/R$. This proves the [desired bound](../SquarePacking/SquareCovering/Rigidity/TransportBound.lean), as both $1/\theta$ and $R\theta$ are constant multiples of $\sqrt R$. The argument also covers $E=0$ and does not require $L>2R$.

## From the wall to an interior section

Multiplication by $2\overline V$ and taking real parts removes the entire term $iHV$. The absolute divergence of $(G|V|^2,|V|^2)$ is bounded by the cost density above. Integrate over $[-R,L+R]\times[-2R,y]$. The side fluxes vanish and the incoming energy is at least $L-2R$ when the interior is nonempty. The two transverse margins cost at most $4R$.

[Lean checks this integration](../SquarePacking/SquareCovering/Rigidity/Current/Balance.lean), the [comparison to the center phases](../SquarePacking/SquareCovering/Rigidity/Current/Carrier.lean) and the [averaged projection bound](../SquarePacking/SquareCovering/Rigidity/ProjectionAverage.lean). The resulting integrated phase loss over each interior section is $O(R+E\sqrt R+E^2/R)$.

The current and the oscillatory test adapt ideas from [*Wasted area in a square packed with unit squares*](https://hexagonmath.org/pdf/2611.01452v1), an anonymous manuscript contributed by Alex Gerko under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The use of full weighted covering tiles, first ownership and an error for both overlap and overhang is specific to covers.
