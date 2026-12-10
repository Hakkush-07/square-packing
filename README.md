# Square Packing

*Hakan Karakuş*

Start with a $k\times k$ grid of unit squares. How much area must go to waste if the side grows by half a unit? How many tiles must come out before the side can shrink at all? A strip measure bounds the side needed for any nonsquare number of tiles from eight onwards. The deletion threshold in a square gives an explicit lower bound in a cube. In higher dimensions, the manuscript compares wasted volume directly with wasted area in the plane. All pieces may be moved and rotated independently. Their boundaries may touch and their interiors are disjoint.

## The cost of half a unit in square packing

```math
W\left(k+\tfrac{1}{2}\right) = \Theta\left(k^{3/5}\right) \qquad (k\to\infty)
```

$W(x)$ is the least area left uncovered by a packing of unit squares in a square of side $x$. The Lean proof gives $W(k+\tfrac12)\ge c k^{3/5}$ for an absolute $c>0$ and every positive integer $k$. Independent constructions of Bui and McClenagan give the matching upper bound $W(x)=O(x^{3/5})$ for all sufficiently large real $x$. [Bui’s construction](https://arxiv.org/abs/2508.04603v2) · [McClenagan’s construction](https://arxiv.org/abs/2602.01484)

![As the side length grows from 2 to 4, navy unit squares fit inside a yellow square. The graph beside the packing traces the wasted area, which drops to zero at each integer.](docs/assets/packing-sweep.gif)

As $x$ grows, the wasted area rises until more tiles fit and the graph drops. The moving dot leaves a small yellow square on the graph at each half-integer, $x=2.5$ and $x=3.5$. The last tilted arrangement in the animation is Walter Trump’s packing of eleven squares. [Trump’s construction](https://trump.de/square-packing/index.htm)

Half-integer sides attain the worst-case order of growth. Roth and Vaughan proved a lower bound of order $k^{1/2}$ on this sequence in 1978. Chung and Graham’s Challenge 3 asks whether that exponent can be raised by a fixed $\varepsilon>0$. The theorem answers it with $\varepsilon=1/10$. [Roth and Vaughan](https://doi.org/10.1016/0097-3165(78)90005-5) · [Chung and Graham, §5](https://fanchung.ucsd.edu/wp/spacking.pdf#page=12)

The revised proof uses the diagonal Fourier mode $e^{2\pi i(x+y)}$ to measure the squared tilt of nearly aligned tiles. It gives a single lower bound for rectangles of arbitrary real side lengths. [Small-angle estimate in Lean](SquarePacking/Fourier/DiagonalRigidity.lean#L194)

[Paper](papers/the-cost-of-half-a-unit-in-square-packing.pdf) · [LaTeX source](papers/the-cost-of-half-a-unit-in-square-packing.tex) · [Proof overview](docs/wasted-space.md) · [Lean theorem](SquarePacking/WastedSpace.lean#L32)

## The cost of shrinking a perfectly tiled square

```math
c^{\ast}(k) = \Theta\left(k^{3/8}\right) \qquad (k\to\infty)
```

$c^{\ast}(k)+1$ is the minimum number of tiles that must be removed from a $k\times k$ grid before the rest fit in a strictly smaller square. The Lean proof gives $c^{\ast}(k)\ge c k^{3/8}$ for an absolute $c>0$ and all sufficiently large integers $k$. Ryu constructed packings giving the matching upper bound. [Ryu’s construction](https://doi.org/10.5281/zenodo.23278927)

![Four tiles fade one by one from a 3-by-3 grid. The center tile turns and the four corner tiles slide inward as the boundary shrinks.](docs/assets/shrinking-square.gif)

After three deletions, the six remaining unit squares still need side $3$. After the fourth, the remaining five fit at side $2+1/\sqrt{2}$. Thus $c^{\ast}(3)=3$. [Six-square theorem](https://doi.org/10.37236/1631) · [Five-square packing](https://erich-friedman.github.io/papers/squares/squares.html)

This threshold also measures the jump in wasted space. As $x$ approaches a positive integer $k$ from below, $W(x)$ tends to $c^{\ast}(k)+1$. At $k$ the grid fills the square and $W(k)=0$.

A horizontal cut through opposite sides of a tile uses at least one unit of width. On a line of width strictly less than $k$, at most $k-1$ such cuts can fit side by side. Write $E$ for the number of missing tiles. For tiles tilted by at most $E^{-2/3}$, the single-mode estimate from the wasted-space proof bounds the sum of the squared angles by $C E^{5/3}$. Counting the missing width across heights then gives $k\le C' E^{8/3}$. [Horizontal-chord count](SquarePacking/Deficiency/ChordCounting.lean#L162) · [Height estimate](SquarePacking/Deficiency/CompressionNecessity.lean#L112) · [Shared rigidity estimate](SquarePacking/Fourier/IntegerRigidity.lean#L13) · [Deduction of the exponent](SquarePacking/Deficiency/Compression.lean#L82)

[Paper](papers/the-cost-of-shrinking-a-perfectly-tiled-square.pdf) · [LaTeX source](papers/the-cost-of-shrinking-a-perfectly-tiled-square.tex) · [Lean lower bound](SquarePacking/Deficiency.lean#L23) · [Lean left-limit theorem](SquarePacking/Deficiency.lean#L32)

## Minimum side lengths from the strip measure

```math
s(k^2-1)=k \qquad (k\ge 2)
```

Let $s(N)$ be the smallest side length of a square that can contain $N$ unit squares. Removing one tile from a $k\times k$ grid still leaves a packing that needs side length $k$, even after rearranging the tiles. For every nonsquare integer $N\ge8$, the same strip measure gives an explicit improvement over the area bound.

```math
s(N)\ \ge\ \frac12+\sqrt{N-\lfloor\sqrt N\rfloor+\frac14}\ >\ \sqrt N.
```

For an $a\times b$ rectangle with $a\ge2$ and $b\ge3$, the measure counts ordinary area between heights $1$ and $b-1$, and half the length along each of those two lines. At heights $4/5$ and $b-4/5$, each point with integer abscissa strictly between $0$ and $a$ has mass $1/2$. [Strip measure](SquarePacking/StripMeasure/Measure.lean#L29)

![In a 4-by-4 square, the yellow band between heights 1 and 3 has area density 1. Its two horizontal navy lines have line density ½. Each dot at x = 1, 2, or 3 on the rows at heights 4/5 and 16/5 has mass ½.](docs/assets/strip-measure.svg)

The $4\times4$ square has total mass $8+4+3=15$. If 15 unit squares fit in a smaller square, the packing could be enlarged slightly inside the $4\times4$ square. The 15 disjoint tile interiors would each have mass greater than one, so their combined mass would exceed 15. The grid gives the matching upper bound, hence $s(15)=4$. The same count gives the rectangle bound when the packing has width less than $a$ and height less than $b$. [Total mass](SquarePacking/StripMeasure/Measure.lean#L52) · [Mass of one tile](SquarePacking/StripMeasure/Measure.lean#L77) · [Rectangle theorem](SquarePacking/StripMeasure/Rectangle.lean#L69)

[Paper](papers/strip-measure.pdf) · [arXiv](https://arxiv.org/abs/2609.37410) · [Lean theorems](SquarePacking/StripMeasure.lean)

## From square packing to cube packing

```math
c_3^{\ast}(k) \ge 1+\left\lfloor\frac{2}{3}c_2^{\ast}(k)\right\rfloor \qquad (k\ge2)
```

Here $c_2^{\ast}=c^{\ast}$ is the planar deletion threshold above. In three dimensions, $c_3^{\ast}(k)+1$ is the fewest cubes that must come out of a $k\times k\times k$ grid before the rest fit in a strictly smaller cube.

```math
c_3^{\ast}(k)=\Omega\left(k^{3/8}\right) \qquad (k\to\infty)
```

The transfer carries the planar lower bound $c_2^{\ast}(k)\ge Ck^{3/8}$ to a cubic lower bound with constant $2C/3$. Write $s_3(N)$ for the least side of a cube that holds $N$ unit cubes. For every fixed number $j$ of deletions, $s_3(k^3-j)=k$ for all sufficiently large $k$.

```math
s_3(k^3-3)=k \qquad (k\ge2)
```

For $k\ge3$, the planar equality $s(k^2-3)=k$ gives $c_2^{\ast}(k)\ge3$. Since $\lfloor(2\cdot3+3)/3\rfloor=3$, the transfer gives $c_3^{\ast}(k)\ge3$ as well.

![Three corner squares fade from a 3-by-3 grid. The six remaining squares become cubes, two full layers of nine slide underneath, and all 24 settle into a cube of side three.](docs/assets/square-to-cube.gif)

The stack shows how $6+9+9=24$ unit cubes fit at side three. The transfer from $s(6)=3$ proves that even after arbitrary rearrangement and rotation, those 24 cubes still require side three.

The local Lean theorem takes the planar equality as its hypothesis. Kearney and Shiu proved the planar case $k=3$, and Bentz proved $k=4,5$. Evan Daniel’s Square Packing Atlas gives the family for $k\ge6$, with Hiroaki Hosono’s Lean verification of the covering certificate. [Planar results and references](https://evand.github.io/square-packing/k2m3/) · [External Lean proof](https://github.com/evand/square-packing/blob/main/lean/VALID7.md) · [Lean deduction for cubes](SquarePacking/CubePacking.lean#L64)

At $k=2$, Hosono’s two-cube theorem gives $s_3(2)=2$. Five cubes therefore need at least side two, and the $2\times2\times2$ grid attains it. [Two-cube theorem](https://github.com/wand125/square-packing/blob/main/problems/cubes-n-dim/spectral/README.md)

[Paper](papers/from-square-packing-to-cube-packing.pdf) · [LaTeX source](papers/from-square-packing-to-cube-packing.tex) · [Lean transfer theorem](SquarePacking/CubePacking.lean#L29) · [Lean asymptotic bound](SquarePacking/CubePacking.lean#L46)

## From square packing to hypercube packing

```math
s_d(k^d-1)=k \qquad (d,k\in\mathbb{Z}_{\ge 2})
```

Let $s_d(N)$ be the least side of a $d$-cube that contains $N$ unit $d$-cubes with disjoint interiors, and let $M_d(x)$ be the maximum number that fit at side $x$. Removing one tile from the regular grid gives $s_d(k^d-1)\le k$. The matching lower bound says that $M_d(x)\le k^d-2$ for every $0\le x<k$, even when the tiles can be translated and rotated independently.

The paper also compares the wasted volume $W_d(x)=x^d-M_d(x)$ with the planar wasted area $W_2(x)$ by extracting unit squares from a slice near a square face of the container. This carries the planar $k^{3/5}$ lower bound at half-integers to every fixed dimension $d\ge2$. As $x$ approaches a positive integer $k$ from below, $W_d(x)$ tends to $c_d^{\ast}(k)+1$, the fewest deletions that permit a smaller side. Taking this limit and using the one-deletion theorem gives the bound on $c_d^{\ast}(k)$ in the table below.

The paper proves all three results for every $d\ge2$. Lean verifies them in dimensions two and three.

[Paper](papers/from-square-packing-to-hypercube-packing.pdf) · [LaTeX source](papers/from-square-packing-to-hypercube-packing.tex) · [Lean theorems](SquarePacking/HypercubePacking.lean) · [Theorem statements and proof status](#theorems)

## Theorems

```lean
import SquarePacking
```

The public theorems are in `SquarePacking.WastedSpace`, `SquarePacking.Deficiency`, `SquarePacking.StripMeasure`, `SquarePacking.CubePacking`, and `SquarePacking.HypercubePacking`. Write $\lVert x\rVert=\min_{n\in\mathbb Z}\lvert x-n\rvert$ for the distance to the nearest integer. Its Lean name is `SquarePacking.integerDistance`. [Packing model](SquarePacking/Geometry/Basic.lean#L29) · [Containment and disjointness](SquarePacking/Geometry/Basic.lean#L155) · [Definition of waste](SquarePacking/Geometry/Basic.lean#L241)

| Statement | Lean formalization |
| --- | --- |
| One absolute $c>0$ gives $W(k+1/2)\ge c k^{3/5}$ for every $k\in\mathbb N$. | [halfInteger_three_fifths](SquarePacking/WastedSpace.lean#L32) |
| For every real $x>0$, put $p=x\lVert x\rVert$. Then $W(x)\ge c\min(p,p^{3/5})$ with one absolute $c>0$. The same constant works in the corresponding rectangle bound. | [uniformWaste_three_fifths](SquarePacking/WastedSpace.lean#L19) |
| For each fixed $0<r<1$, there is a $c_r>0$ such that $W(k+r)\ge c_r k^{3/5}$ for all sufficiently large integers $k$. | [minimumWaste_fixed_fraction_three_fifths](SquarePacking/WastedSpace.lean#L65) |
| There is an absolute $c>0$ such that $c^{\ast}(k)\ge c k^{3/8}$ for all sufficiently large integers $k$. | [cStar_three_eighths](SquarePacking/Deficiency.lean#L23) |
| At each positive integer $k$, the left limit of $W(x)$ equals $c^{\ast}(k)+1$. | [tendsto_minimumWaste_left_cStar](SquarePacking/Deficiency.lean#L32) |
| For nonsquare $N\ge8$, $s(N)\ge\frac12+\sqrt{N-\lfloor\sqrt N\rfloor+\frac14}>\sqrt N$. | [minimumSide_lower](SquarePacking/StripMeasure.lean#L18) |
| For every integer $k\ge2$, $s(k^2-1)=k$. | [minimumSide_sq_sub_one](SquarePacking/StripMeasure.lean#L70) |
| For every integer $k\ge2$, $c_3^{\ast}(k)\ge\lfloor(2c_2^{\ast}(k)+3)/3\rfloor$. | [cStar_transfer](SquarePacking/CubePacking.lean#L29) |
| For all sufficiently large $k$, $c_3^{\ast}(k)\ge c k^{3/8}$ for one absolute $c>0$. | [cStar_three_eighths](SquarePacking/CubePacking.lean#L46) |
| For $k\ge3$, $s(k^2-3)=k$ implies $s_3(k^3-3)=k$. | [minimumSide_cube_sub_three_of_planar](SquarePacking/CubePacking.lean#L64) |
| $s_d(k^d-1)=k$ for all integers $d,k\ge2$. | [Planar proof](SquarePacking/HypercubePacking.lean#L28) · [Cubic proof](SquarePacking/HypercubePacking.lean#L34) · [General deduction assuming single-tile section bounds](SquarePacking/HypercubePacking.lean#L63) |
| For each integer $d\ge2$, there is a $C_d>0$ such that $W_d(x)\ge C_d W_2(x)$ for every real $x\ge1$. One may take $C_2=1$ and $C_3=1/3$. | [Planar identity](SquarePacking/HypercubePacking/Plane.lean#L138) · [Cubic bound](SquarePacking/HypercubePacking.lean#L51) · [General deduction assuming local wall estimates](SquarePacking/HypercubePacking/FaceTransfer.lean#L176) |
| For each integer $d\ge2$, there is an $a_d>0$ such that $c_d^{\ast}(k)\ge 1+\lfloor a_d c_2^{\ast}(k)\rfloor$ for every integer $k\ge2$. One may take $a_d=C_d/2$ in every dimension and $a_3=2/3$ in dimension three. | [Planar bound](SquarePacking/HypercubePacking.lean#L57) · [Cubic bound](SquarePacking/HypercubePacking.lean#L43) · [General deduction from waste transfer and one deletion](SquarePacking/HypercubePacking/Transfer.lean#L30) |
| For all integers $d,k\ge1$, $\lim_{x\uparrow k}W_d(x)=c_d^{\ast}(k)+1$. | [tendsto_minimumWaste_left_cStar](SquarePacking/HypercubePacking/Deficiency.lean#L141) |

## Papers and citations

For a mathematical result, cite the corresponding paper. The BibTeX keys are `karakus2026halfunit` for half-integer waste, `karakus2026shrinking` for the planar deletion threshold, `karakus2026stripmeasure` for the strip measure, `karakus2026cubetransfer` for the explicit cube inequality, and `karakus2026hypercubetransfer` for the arbitrary-dimensional results. [BibTeX for the papers](papers/citations.bib)

For the Lean formalization, cite *Square Packing* using GitHub’s **Cite this repository** button. [Software citation](CITATION.cff)

To typeset the manuscripts with LaTeX sources, run the following command from `papers/`.

```sh
latexmk -pdf *.tex
```

## Verify the proofs

With Elan installed, run these commands from the repository root. The toolchain and dependency manifest pin the versions used for verification. [Install Elan](https://lean-lang.org/install/)

```sh
lake exe cache get
lake build
lake env lean verification/Axioms.lean
lake env bash verification/replay.sh
```

The first command downloads precompiled mathlib dependencies. The build compiles the project from source. The axiom check verifies that the public results and the strip-measure estimates listed in the audit depend only on `propext`, `Classical.choice`, and `Quot.sound`. The last command runs Lean's kernel replay for each project module in a separate process. The root import `import SquarePacking` provides the Lean declarations linked in the theorem table. [Axiom checks](verification/Axioms.lean) · [Kernel replay](verification/replay.sh) · [Verification workflow](.github/workflows/verify.yml)

ChatGPT assisted in developing the mathematical argument. Codex assisted with the Lean formalization.

## Licenses

The Lean source, verification scripts, and build configuration are licensed under the [Apache License 2.0](LICENSE).

Hakan Karakuş licenses the manuscripts in `papers/` and their included sources, this README, the proof overview, and the original figures and animations under [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0).
