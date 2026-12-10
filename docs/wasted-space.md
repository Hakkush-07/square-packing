# Why half-integer squares waste area

A $k$-by-$k$ grid of unit squares leaves $k+\tfrac14$ units of area uncovered when its container grows to side $k+\tfrac12$. How much can we recover by moving and tilting the squares? Write $W(x)$ for the least possible uncovered area at side $x$. The lower bound proved in Lean and the constructions of Bui and McClenagan together give

$$
W(k+\tfrac12)=\Theta(k^{3/5}).
$$

Roth and Vaughan proved a lower bound of order $k^{1/2}$ on this sequence. Chung and Graham’s Challenge 3 asked whether the exponent could exceed $1/2$ by a fixed amount. Here the gain is $1/10$. [Half-integer theorem in Lean](../SquarePacking/WastedSpace.lean#L32) · [Roth and Vaughan](https://doi.org/10.1016/0097-3165(78)90005-5) · [Chung and Graham, §5](https://fanchung.ucsd.edu/wp/spacking.pdf#page=12) · [Bui](https://arxiv.org/abs/2508.04603v2) · [McClenagan](https://arxiv.org/abs/2602.01484)

## A half-unit shift reverses the grid phase

Think of a grid line as carrying the phase $e(t)=\exp(2\pi i t)$, where $t$ is its displacement from the integer grid. A full-unit shift leaves the phase at $1$. A half-unit shift takes it to $-1$. Extend a packing in an $a$-by-$b$ rectangle by aligned grids anchored at its four corners. Passing from bottom to top requires the vertical phase to change from $1$ to $e(b)$ across a width $a$. From left to right the horizontal phase changes from $1$ to $e(a)$ across a height $b$. [Exterior grid construction](../SquarePacking/Geometry/RealExteriorGrid.lean)

Inside a tilted tile, subtract its intrinsic coordinates from the two physical coordinates to get the corresponding grid phases. On an entry or exit edge, the relevant intrinsic coordinate is $0$ or $1$, so the tile phase agrees with the uncovered background. On a lateral edge the phase can jump. The proof applies a smooth cutoff to the tilt. Wherever that cutoff is nonzero, the transport direction lies close to the lateral edge, and its normal speed is bounded by a constant times the uncovered area in a fixed neighborhood of the tile. Summing the resulting flux over all tile edges costs at most a constant times the total waste $E=ab-N$. [Edge-flux estimate in Lean](../SquarePacking/Transport/PhaseEdgeFlux.lean#L36)

Let $\theta_Q$ be the signed angle from alignment, and let $A_{\le t}$ be the sum of $\theta_Q^2$ over tiles with $|\theta_Q|\le t$. Here $X\lesssim Y$ means $X\le CY$ for an absolute constant $C$. For sufficiently small $\sigma>0$, phase transport gives

$$
a\lvert e(b)-1\rvert+b\lvert e(a)-1\rvert
\lesssim E/\sigma+A_{\le K\sigma}.
$$

At half-integer sides both phase differences equal $2$. To turn this into a bound on $E$, we need to control how much of the mismatch nearly aligned tiles can absorb. [Boundary phase estimate in Lean](../SquarePacking/WastedSpace/BoundaryCost.lean#L23)

## How one Fourier mode measures tilt

Test a tile against the diagonal wave $e(x+y)$. The integral vanishes on an aligned unit square. For a square centered at $(x_Q,y_Q)$ and tilted by a small angle $\theta$, the integral is exactly $-e(x_Q+y_Q)\nu(\theta)$, where

$$
\nu(\theta)=-S(\cos\theta+\sin\theta)S(\cos\theta-\sin\theta),
\qquad S(t)=\frac{\sin(\pi t)}{\pi t},\quad S(0)=1.
$$

The two arguments of $S$ move to opposite sides of its simple zero at $1$. This makes $\nu(\theta)$ positive and comparable to $\theta^2$ for small nonzero tilts of either sign. The center phases still vary from tile to tile. The proof multiplies the diagonal wave by a smoothed prediction of the conjugate center phase so that those contributions add. [Signed tile response](../SquarePacking/Fourier/RotatedFrequency.lean#L183) · [Single diagonal moment](../SquarePacking/Fourier/DiagonalMoment.lean#L52)

There are two estimates for the resulting integral. On the tiles it reads off the small-angle energy. Over the whole rectangle the wave cancels, up to the cost of the uncovered area, the cutoff and the derivatives of the smoothed weight. Taking the angular cutoff to be $\tau^2$ and the smoothing radius to be $1/\tau$ gives

$$
A_{\le\tau^2}\lesssim 1+\frac{E}{\tau^2}+\tau E^2.
$$

For large waste, put $\tau=E^{-1/3}$. Both error terms then equal $E^{5/3}$, and the angular cutoff is $E^{-2/3}$. Taking $\sigma$ to be a sufficiently small constant times $E^{-2/3}$ in the boundary estimate gives the same order for $E/\sigma$. For bounded waste the coarse estimate $A\lesssim E^2$ permits a fixed cutoff. [Energy bound for every real rectangle](../SquarePacking/Fourier/DiagonalRigidity.lean#L194) · [Choice of scale in Lean](../SquarePacking/Fourier/DiagonalRigidity.lean#L235)

## Why the distance to an integer appears

Write $\lVert t\rVert$ for the distance to the nearest integer. Since $\lvert e(t)-1\rvert=2\sin(\pi\lVert t\rVert)\ge4\lVert t\rVert$, the boundary estimate yields

$$
P=\max\{a\lVert b\rVert,b\lVert a\rVert\}\lesssim E+E^{5/3}.
$$

Every packing therefore has $E\gtrsim\min\{P,P^{3/5}\}$. For a square put $p=x\lVert x\rVert$. Taking the best packing gives $W(x)\gtrsim\min\{p,p^{3/5}\}$. At $x=k+\tfrac12$ the distance is exactly $1/2$. More generally, at $x=k+r$ with $0<r<1$ fixed it is $\min(r,1-r)$, giving $W(k+r)=\Theta_r(k^{3/5})$ with either external upper construction. [Rectangle and square lower bounds](../SquarePacking/WastedSpace.lean#L19) · [Fixed fractional part](../SquarePacking/WastedSpace.lean#L65)

The linear branch is visible just above an integer. At $x=k+1/k^2$ with $k\ge3$, the grid of $k^2$ squares fits, and area alone rules out one more tile. Thus $W(x)=2/k+1/k^4$, while $p=1/k+1/k^4$.

## The paper and the Lean proof

Both proofs use one diagonal mode and the energy estimate above. The paper integrates the phase error over a strip. Lean verifies the edge-flux bound separately and obtains the phase predictions using the November proof’s regularized fields, with an estimate for the characteristics it discards. It bounds the interaction of the two transported densities in incoming coordinates. For Fourier cancellation it uses centered primitives on the rectangle and bounds the cubic remainder in the tile response. The November proof used a product of Fejér kernels and a four-copy construction at half-integer sides. [Revised paper](../papers/the-cost-of-half-a-unit-in-square-packing.pdf) · [Lean phase predictions](../SquarePacking/Transport/RealPrediction.lean#L151) · [Transverse density bound](../SquarePacking/Transport/JointFlow.lean#L109) · [November version](https://github.com/Hakkush-07/square-packing/tree/e12e5458523741d8fd8258ff3e1179d971898f19) · [Verification commands](../README.md#verify-the-proofs)
