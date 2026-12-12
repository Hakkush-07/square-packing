# Square Packing

*Hakan Karakuş*

Start with a $k\times k$ grid of unit squares. How much area must go to waste if the side grows by half a unit? How many tiles must come out before the side can shrink at all? A strip measure bounds the side needed for any nonsquare number of tiles from eight onwards. In higher dimensions, planar packings give lower bounds on wasted volume and on the number of deletions needed to shrink a grid. All pieces may be moved and rotated independently. Their boundaries may touch and their interiors are disjoint.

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

A horizontal cut through opposite sides of a tile uses at least one unit of width. On a line of width strictly less than $k$, at most $k-1$ such cuts can fit side by side. Write $E$ for the number of missing tiles. For tiles tilted by at most $E^{-2/3}$, the single-mode estimate from the wasted-space proof bounds the sum of the squared angles by $C E^{5/3}$. Counting the missing width across heights then gives $k\le C' E^{8/3}$. [Horizontal-chord count](SquarePacking/Deficiency/ChordCounting.lean#L214) · [Height estimate](SquarePacking/Deficiency/CompressionNecessity.lean#L126) · [Shared rigidity estimate](SquarePacking/Fourier/IntegerRigidity.lean#L13) · [Deduction of the exponent](SquarePacking/Deficiency/Compression.lean#L82)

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

<a name="from-square-packing-to-cube-packing"></a>
<a name="from-square-packing-to-hypercube-packing"></a>

## Cube and hypercube packing

```math
\liminf_{k\to\infty}\frac{c_3^{\ast}(k)}{c_2^{\ast}(k)}\ge\frac{39}{28},
\qquad s_d(k^d-1)=k \quad(d,k\ge2).
```

Here $c_d^{\ast}(k)+1$ is the fewest deletions that let a grid of $k^d$ unit hypercubes fit in a smaller box. Two finite inequalities compare the cubic and planar thresholds and give the asymptotic factor $39/28$ above. At side three, Lean proves $s_3(19)=3$. Even after eight deletions from a $3\times3\times3$ grid, the remaining cubes still need the full side. In every dimension $d\ge2$, deleting just one tile still requires the full side length $k$. [Higher-dimensional results, animation and Lean proofs](docs/higher-dimensional-packing.md)

For every real side length $L\ge1$, a direct three-dimensional construction gives **$W_3(L)=O(L^{3/2})$** for the least volume left uncovered by unit cubes. Lean verifies the upper bound without any planar packing estimate. The matching lower bound at half-integers still depends on a boundary phase estimate. [Lean proof](SquarePacking/CubePacking/CubicWaste.lean#L87) · [Construction and verification status](docs/higher-dimensional-packing.md#asymptotic-bounds-in-three-dimensions)

For strict compression, Lean verifies $c_3^{\ast}(k)=O(k^{7/5})$ using Ryu’s planar staircase construction as formalized by Evan Daniel. The working manuscript’s argument that $c_3^{\ast}(k)/c_2^{\ast}(k)\to\infty$ still needs a linear flux estimate at edges and vertices in Lean. [Cubic asymptotic bounds and manuscript](docs/higher-dimensional-packing.md#the-shell-construction-and-strict-compression)

## Theorems

```lean
import SquarePacking
```

The table lists the planar results in `SquarePacking.WastedSpace`, `SquarePacking.Deficiency`, and `SquarePacking.StripMeasure`. Write $\lVert x\rVert=\min_{n\in\mathbb Z}\lvert x-n\rvert$ for the distance to the nearest integer. Its Lean name is `SquarePacking.integerDistance`. [Packing model](SquarePacking/Geometry/Basic.lean#L29) · [Containment and disjointness](SquarePacking/Geometry/Basic.lean#L155) · [Definition of waste](SquarePacking/Geometry/Basic.lean#L241)

| Statement | Lean formalization |
| --- | --- |
| One absolute $c>0$ gives $W(k+1/2)\ge c k^{3/5}$ for every $k\in\mathbb N$. | [halfInteger_three_fifths](SquarePacking/WastedSpace.lean#L32) |
| For every real $x>0$, put $p=x\lVert x\rVert$. Then $W(x)\ge c\min(p,p^{3/5})$ with one absolute $c>0$. The same constant works in the corresponding rectangle bound. | [uniformWaste_three_fifths](SquarePacking/WastedSpace.lean#L19) |
| For all sufficiently large integers $k$, $W(k-\delta)\ge c k^{3/8}$ uniformly over $0<\delta\le\tfrac12$. | [minimumWaste_below_integer_three_eighths](SquarePacking/WastedSpace/BelowInteger.lean#L132) · [Proof overview](docs/wasted-space.md#approaching-an-integer-from-below) |
| For each fixed $0<r<1$, there is a $c_r>0$ such that $W(k+r)\ge c_r k^{3/5}$ for all sufficiently large integers $k$. | [minimumWaste_fixed_fraction_three_fifths](SquarePacking/WastedSpace.lean#L65) |
| There is an absolute $c>0$ such that $c^{\ast}(k)\ge c k^{3/8}$ for all sufficiently large integers $k$. | [cStar_three_eighths](SquarePacking/Deficiency.lean#L23) |
| At each positive integer $k$, the left limit of $W(x)$ equals $c^{\ast}(k)+1$. | [tendsto_minimumWaste_left_cStar](SquarePacking/Deficiency.lean#L32) |
| For nonsquare $N\ge8$, $s(N)\ge\frac12+\sqrt{N-\lfloor\sqrt N\rfloor+\frac14}>\sqrt N$. | [minimumSide_lower](SquarePacking/StripMeasure.lean#L18) |
| For every integer $k\ge2$, $s(k^2-1)=k$. | [minimumSide_sq_sub_one](SquarePacking/StripMeasure.lean#L70) |

The higher-dimensional theorem tables cover [cubes in three dimensions](docs/higher-dimensional-packing.md#packing-cubes-in-three-dimensions) and [hypercubes in arbitrary dimension](docs/higher-dimensional-packing.md#packing-hypercubes-in-arbitrary-dimension).

## Papers and citations

The planar papers use the BibTeX keys `karakus2026halfunit` for half-integer waste, `karakus2026shrinking` for the deletion threshold, and `karakus2026stripmeasure` for the strip measure. The higher-dimensional papers use `karakus2026cubetransfer` for the $2/3$ cube transfer, `karakus2026hypercubetransfer` for the arbitrary-dimensional results, `karakus2026twentytwocubes` for the 22-cube theorem, and `karakus2026cubeasymptotics` for cubic deficiency and wasted volume. [BibTeX for the papers](papers/citations.bib)

For the six-face cube transfers or the Lean formalization, cite *Square Packing* using GitHub’s **Cite this repository** button. [Software citation](CITATION.cff) · [Six-face theorems](SquarePacking/CubePacking/StrongTransfer.lean)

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

The first command downloads precompiled mathlib dependencies. The build compiles the project from source. The audit checks that the listed declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The final command replays each project module and each vendored planar staircase module through Lean’s kernel. The root import `import SquarePacking` provides the planar, cubic, and hypercube theorems. [Axiom checks](verification/Axioms.lean) · [Kernel replay](verification/replay.sh) · [Verification workflow](.github/workflows/verify.yml)

ChatGPT assisted in developing the mathematical argument. Codex assisted with the Lean formalization.

## Licenses

The original Lean source, verification scripts, and build configuration use the Apache License 2.0. Evan Daniel’s planar staircase formalization in `vendor/evand/` retains its MIT license. [Apache License 2.0](LICENSE) · [Third-party source and license](vendor/evand/README.md)

Hakan Karakuş licenses the manuscripts in `papers/` and their included sources, this README, the Markdown documents in `docs/`, and the original figures and animations under [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0).
