# Wasted space in square packing

*Hakan Karakuş*

This paper settles the asymptotic growth rate of wasted space at half-integer side lengths $k+\tfrac{1}{2}$ by proving a lower bound of order $k^{3/5}$ that matches the known upper bound.

Let $W(x)$ be the least area left uncovered when unit squares are packed into a square of side $x$. Each tile may rotate independently. Boundaries may touch and interiors are disjoint. At an integer side length, a grid covers the square exactly.

**Half-integer theorem.** There is an absolute constant $c>0$ such that, for every integer $k\ge 1$,

```math
W\left(k+\tfrac{1}{2}\right) \ge c k^{3/5}.
```

[Proof overview](docs/wasted-space.md) · [Full paper](paper/the-cost-of-half-a-unit-in-square-packing.pdf) · [Lean theorem](SquarePacking/WastedSpace.lean#L18)

Roth and Vaughan proved a lower bound of order $k^{1/2}$ in 1978. Chung and Graham’s Challenge 3 asks whether this exponent can be increased by a fixed $\varepsilon>0$. The theorem answers it with $\varepsilon=1/10$. [Roth and Vaughan](https://doi.org/10.1016/0097-3165(78)90005-5) · [Chung and Graham, §5](https://fanchung.ucsd.edu/wp/spacking.pdf#page=12)

![As the side length grows from 2 to 4, navy unit squares fit inside a yellow square. The graph beside the packing traces the wasted area, which drops to zero at each integer.](docs/assets/packing-sweep.gif)

As $x$ grows, the wasted area rises until more tiles fit and the graph drops. The moving dot leaves a small yellow square on the graph at each half-integer, $x=2.5$ and $x=3.5$. The last tilted arrangement in the animation is Walter Trump’s packing of eleven squares. [Trump’s construction](https://trump.de/square-packing/index.htm)

The lower bound is formalized in Lean. Constructions of Bui and McClenagan give the matching upper bound $W(x)=O(x^{3/5})$ for all sufficiently large real $x$. Together these results give $W(k+\tfrac12)=\Theta(k^{3/5})$, so half-integer sides attain the worst-case order of growth. [Bui’s construction](https://arxiv.org/abs/2508.04603v2) · [McClenagan’s construction](https://arxiv.org/abs/2602.01484)

## Theorems

```lean
import SquarePacking.WastedSpace
```

The three theorems are in the `SquarePacking.WastedSpace` namespace. Write $\lVert x\rVert=\min_{n\in\mathbb Z}\lvert x-n\rvert$ for the distance to the nearest integer. Its Lean name is `SquarePacking.integerDistance`. [Public theorem file](SquarePacking/WastedSpace.lean) · [Packing model](SquarePacking/Geometry/Basic.lean#L29) · [Containment and disjointness](SquarePacking/Geometry/Basic.lean#L155) · [Definition of waste](SquarePacking/Geometry/Basic.lean#L241)

| Statement | Lean declaration |
| --- | --- |
| One absolute $c>0$ gives $W(k+1/2)\ge c k^{3/5}$ for every $k\in\mathbb N$. | [halfInteger_three_fifths](SquarePacking/WastedSpace.lean#L18) |
| For every real $x>0$, put $p=x\lVert x\rVert$. Then $W(x)\ge c\min(p,p^{3/5})$ with one absolute $c>0$. The same constant works in the corresponding rectangle bound. | [uniformWaste_three_fifths](SquarePacking/WastedSpace.lean#L29) |
| For each fixed $0<r<1$, there is a $c_r>0$ such that $W(k+r)\ge c_r k^{3/5}$ for all sufficiently large integers $k$. | [minimumWaste_fixed_fraction_three_fifths](SquarePacking/WastedSpace.lean#L41) |

## Paper

Hakan Karakuş, *The cost of half a unit in square packing*. The paper gives the full geometric and Fourier arguments. To typeset it, run `latexmk -pdf the-cost-of-half-a-unit-in-square-packing.tex` inside `paper/`. [Manuscript PDF](paper/the-cost-of-half-a-unit-in-square-packing.pdf) · [LaTeX source](paper/the-cost-of-half-a-unit-in-square-packing.tex) · [Citation metadata](CITATION.cff)

## Verify the proofs

With Elan installed, run these commands from the repository root. The toolchain and dependency manifest pin the versions used for verification. [Install Elan](https://lean-lang.org/install/)

```sh
lake exe cache get
lake build
lake env lean verification/Axioms.lean
lake env bash verification/replay.sh
```

The first command downloads precompiled mathlib dependencies. The build compiles the project from source. The axiom check verifies that the three public results depend only on `propext`, `Classical.choice`, and `Quot.sound`. The last command runs Lean's kernel replay for each project module in a separate process. The root import `import SquarePacking` also provides all three theorems. [Axiom checks](verification/Axioms.lean) · [Kernel replay](verification/replay.sh) · [Verification workflow](.github/workflows/verify.yml)

ChatGPT assisted in developing the mathematical argument. Codex assisted with the Lean formalization.

## Licenses

The Lean source, verification scripts, and build configuration are licensed under the [Apache License 2.0](LICENSE).

Hakan Karakuş licenses the manuscript (PDF and LaTeX), this README, the proof overview, and the original figures and animations under [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0).
