# Why half-integer squares waste area

[Planar results](../results/square-packing.md) · [Paper](../papers/the-cost-of-half-a-unit-in-square-packing.pdf) · [Lean statements](../results/square-packing.md#lean-coverage)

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

The two arguments of $S$ move to opposite sides of its simple zero at $1$. This makes $\nu(\theta)$ positive and comparable to $\theta^2$ for small nonzero tilts of either sign. The center phases still vary from tile to tile. The proof multiplies the diagonal wave by a smoothed prediction of the conjugate center phase so that those contributions add. [Signed tile response](../SquarePacking/Fourier/RotatedFrequency.lean#L183) · [Single diagonal moment](../SquarePacking/Fourier/DiagonalMoment.lean#L51)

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

## Approaching an integer from below

One absolute constant $c>0$ works for every sufficiently large integer $k$ and every shortfall in the half-interval below it.

$$
W(k-\delta)\ge c k^{3/8},\qquad 0<\delta\le\tfrac12.
$$

A horizontal section of width $k-\delta$ can contain at most $k-1$ central chords of unit tiles. This leaves at least $1-\delta\ge\tfrac12$ to account for on each tested line. Measuring waste in the actual container preserves this half-unit even when $\delta$ depends on $k$. The proof also gives $W(a,b)\gtrsim\max\{b^{3/8},b/a\}$ for integer heights $b$ sufficiently large and widths $a\ge1$ within half a unit strictly below an integer. [Square and rectangle bounds](../SquarePacking/WastedSpace/BelowInteger.lean#L126) · [Phase estimate on real sections](../SquarePacking/Transport/RealSectionDefect.lean)

For a prescribed count $n=k^2-m$, $0\le m\le k$, the verified consequence is $s(n)^2-n\ge\min\{m,c k^{3/8}\}$. The full proposed profile for $W(k-\delta)$ also has terms $k^{6/11}\delta^{3/11}$ and $k^{3/5}\delta^{2/5}$. Proving that profile requires the other two lower bounds and a matching packing construction. [Prescribed-count theorem](../SquarePacking/WastedSpace/BelowInteger.lean#L192)

## Adding squares to a grid

At side $k+\varepsilon$, remove the interval $[0,\varepsilon)$ from each coordinate period and assign density $1/(1-\varepsilon)$ on the remainder. The product integrates to $k^2$ on the board. Its absolute error against uniform area on a rotated tile is at most $24\varepsilon$ for $0<\varepsilon\le1/2$. Daniel proved the sharper one-sided loss bound $8\varepsilon\theta^2$ for a tile of inclination $\theta$. His slit stability and Fourier estimates then give $s(k^2+m)-k\gtrsim\max\{k^{-1/2},m^{3/8}k^{-5/8}\}$ for $1\le m\le k$. [Original test](../SquarePacking/WastedSpace/AboveInteger.lean) · [Signed tile estimate](../vendor/evand/above-int/AboveInt/SignedTileBound.lean#L1869) · [Combined bound](../vendor/evand/above-int/AboveInt/SqrtAboveInteger.lean#L847)

Multiplying the retained weight by $1+100\varepsilon(p(x)+p(y))$ and normalizing again singles out nearly aligned tiles whose centres deviate from the grid in both coordinates. The formal proof uses a continuous piecewise-linear axial function $p$ that vanishes near integers. For sufficiently small $\varepsilon>0$, every packing of more than $k^2$ tiles at side $k+\varepsilon$ has uncovered area $E\ge c\varepsilon^{-3/2}$. The constant is uniform in the packing and in $k$. [Manuscript](../papers/one-more-square-above-a-grid.pdf) · [Waste obstruction](../SquarePacking/WastedSpace/GridThreshold.lean#L454)

The modified test has board mass $k^2$ and a tile of inclination $\theta$ loses at most $808\varepsilon\theta^2$. If either centre phase is within $1/10$ of an integer, a sufficiently small tilt and slit width give tile mass at least one. To prove this sign, dissect the tile into a lattice fundamental region, two overlaps and a central hole. When the slits remove at most $\theta^2/80$ from the overlaps, the unmasked axial gain pays for the loss. For larger losses, either the original test already has enough surplus or the slits cover the middle $98\%$ of each short projection. In the latter case the retained corners of the hole can be matched to disjoint retained pieces of the overlaps. This treats every position of the slit endpoints. [Uniform tile estimate](../SquarePacking/WastedSpace/GridThreshold/Weight.lean) · [Dissection](../SquarePacking/WastedSpace/GridThreshold/TileDissection.lean) · [Small overlap loss](../SquarePacking/WastedSpace/GridThreshold/OverlapSign.lean) · [Slit coverage](../SquarePacking/WastedSpace/GridThreshold/Retention.lean) · [Four-corner comparison](../SquarePacking/WastedSpace/GridThreshold/CoreSign.lean)

For the cutoff at inclination scale $K\varepsilon$, let $X$ be the retained angular energy and $Y$ the uncovered area outside the slits. The grid-cell proof, including the thin outer border, gives $m+Y/4\le 808\varepsilon X$. For any square board the number $M$ of small tiles missing both grid lines satisfies $M\le C(E+\mathcal A)^2$, where $\mathcal A$ is the total squared inclination. Lean also bounds the diagonal Fourier sum for a given smooth phase, with an absolute coefficient on $Y/(K\varepsilon)$. [Cell cancellation](../SquarePacking/WastedSpace/GridThreshold/Cells.lean) · [Transverse count](../SquarePacking/WastedSpace/GridThreshold/PhaseCount.lean) · [Axial packing estimate](../SquarePacking/WastedSpace/GridThreshold/AxialPacking.lean) · [Diagonal sum and tile response](../SquarePacking/WastedSpace/GridThreshold/FourierCells.lean)

At the transport scale $\tau=\sqrt{\varepsilon}$, the averaged excess secant has total variation at most $C(\varepsilon E+\tau Y)$. The predicted phase on each board section differs from the tile phase in $L^1$ by at most $C(E+Y/\tau)$. Averaging the two predictions at radius $1/\varepsilon$ gives a smooth diagonal test $\psi$. Its weighted centre error is at most $C_K(\varepsilon E^2+\tau EY)$, and $\int_{\mathbb R^2}|\psi_{xy}|\le C\varepsilon E^2$. The inclination-weighted first and pure second derivatives on the tiles also cost at most $C_K(\varepsilon E^2+\tau EY)$. Together these prove the Fourier estimate for arbitrary square packings. [Section prediction](../SquarePacking/WastedSpace/GridThreshold/PhasePrediction.lean) · [Smoothed centre error](../SquarePacking/WastedSpace/GridThreshold/SmoothedCenters.lean) · [Mixed derivative](../SquarePacking/WastedSpace/GridThreshold/SmoothedMixed.lean) · [Tile derivative estimates](../SquarePacking/WastedSpace/GridThreshold/SmoothedDerivatives.lean)

Combining the tile sign, transverse count and Fourier estimate proves the waste obstruction and the lower bound $s(k^2+m)-k\ge a(k^{-2/5}+m/k)$ for all $1\le m\le k$. The grid count remains exactly $k^2$ for $0\le t<a k^{-2/5}$ at side $k+t$, so $W(k+t)=2kt+t^2$ there. These are unconditional Lean theorems. The matching upper bound uses the cited constructions for $W(x)\le Bx^{3/5}$, and Lean verifies the deduction from that estimate. [Uniform side lower bound](../SquarePacking/WastedSpace/GridThreshold.lean#L461) · [Exact grid plateau](../SquarePacking/WastedSpace/GridThreshold.lean#L505) · [Upper-bound deduction](../SquarePacking/WastedSpace/GridThreshold.lean#L513) · [Bui](https://arxiv.org/abs/2508.04603v2) · [McClenagan](https://arxiv.org/abs/2602.01484)

## The paper and the Lean proof

Both proofs use one diagonal mode and the energy estimate above. The paper integrates the phase error over a strip. Lean verifies the edge-flux bound separately and obtains the phase predictions using the November proof’s regularized fields, with an estimate for the characteristics it discards. It bounds the interaction of the two transported densities in incoming coordinates. For Fourier cancellation it uses centered primitives on the rectangle and bounds the cubic remainder in the tile response. The November proof used a product of Fejér kernels and a four-copy construction at half-integer sides. [Revised paper](../papers/the-cost-of-half-a-unit-in-square-packing.pdf) · [Lean phase predictions](../SquarePacking/Transport/RealPrediction.lean#L146) · [Transverse density bound](../SquarePacking/Transport/JointFlow.lean#L109) · [November version](https://github.com/Hakkush-07/square-packing/tree/e12e5458523741d8fd8258ff3e1179d971898f19) · [Verification commands](verification.md#lean-proofs)
