# Papers and citations

Hakan Karakuş · [Square Packing](../README.md) · [BibTeX for all ten papers](citations.bib) · [Verification guide](../docs/verification.md)

Each title opens the local PDF. The topic links lead to the results and their Lean proofs.

| Topic | Paper | Source or preprint | BibTeX key |
| --- | --- | --- | --- |
| [Planar waste](../results/square-packing.md#the-cost-of-half-a-unit-in-square-packing) | [The cost of half a unit in square packing](the-cost-of-half-a-unit-in-square-packing.pdf) | [LaTeX](the-cost-of-half-a-unit-in-square-packing.tex) | `karakus2026halfunit` |
| [Sharp half-integer minimum](../results/square-packing.md#how-little-can-half-a-unit-cost) | [How little can half a unit cost?](how-little-can-half-a-unit-cost.pdf) | [LaTeX](how-little-can-half-a-unit-cost.tex) | `karakus2026finitewaste` |
| [Göbel packings](../results/square-packing.md#local-optimality-of-staircase-packings) | [Thirteen squares that prevent compression](thirteen-squares-that-prevent-compression.pdf) | [LaTeX](thirteen-squares-that-prevent-compression.tex) | `karakus2026thirteen` |
| [Planar deficiency](../results/square-packing.md#the-cost-of-shrinking-a-perfectly-tiled-square) | [The cost of shrinking a perfectly tiled square](the-cost-of-shrinking-a-perfectly-tiled-square.pdf) | [LaTeX](the-cost-of-shrinking-a-perfectly-tiled-square.tex) | `karakus2026shrinking` |
| [Strip measure](../results/square-packing.md#minimum-side-lengths-from-the-strip-measure) | [A counterexample to Nagamochi’s scoring lemma and a new rectangle packing bound](strip-measure.pdf) | [arXiv 2609.37410](https://arxiv.org/abs/2609.37410) | `karakus2026stripmeasure` |
| [Cube transfer](../results/cubic-asymptotics.md#packing-cubes-in-three-dimensions) | [From square packing to cube packing](from-square-packing-to-cube-packing.pdf) | [LaTeX](from-square-packing-to-cube-packing.tex) | `karakus2026cubetransfer` |
| [Arbitrary dimension](../results/hypercube-packing.md#packing-hypercubes-in-arbitrary-dimension) | [From square packing to hypercube packing](from-square-packing-to-hypercube-packing.pdf) | [LaTeX](from-square-packing-to-hypercube-packing.tex) | `karakus2026hypercubetransfer` |
| [Finite cube packings](../results/finite-cube-packing.md#why-22-cubes-need-side-three) | [Twenty-two unit cubes require a cube of side three](twenty-two-unit-cubes-require-a-cube-of-side-three.pdf) | [LaTeX](twenty-two-unit-cubes-require-a-cube-of-side-three.tex) | `karakus2026twentytwocubes` |
| [Cubic asymptotics](../results/cubic-asymptotics.md) | [Asymptotic bounds for deficiency and wasted volume in cube packing](asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.pdf) (working manuscript) | [LaTeX](asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.tex) | `karakus2026cubeasymptotics` |
| [Planar piercing](../results/piercing-density.md#piercing-unit-squares-in-the-plane) | [On the optimal piercing density of unit squares](on-the-optimal-piercing-density-of-unit-squares.pdf) | [LaTeX](on-the-optimal-piercing-density-of-unit-squares.tex) | `karakus2026piercing` |

*From square packing to cube packing* proves the [finite transfers](../results/cubic-asymptotics.md#packing-cubes-in-three-dimensions), including the extra deletion in dimension three. The [finite cube catalog](../results/finite-cube-packing.md) explains the independent 21-point method, the weighted argument, and the computer-assisted proof for 17 cubes. Cite the corresponding paper for a manuscript result and [the repository](../CITATION.cff) for the Lean proofs and verification code.

In the cubic asymptotics manuscript, Section 10 proves the direct $O(L^{3/2})$ upper bound for wasted volume. This construction is formalized in Lean. Several lower bounds in the same paper depend on analytic estimates that remain to be formalized. The [cubic asymptotics guide](../results/cubic-asymptotics.md) identifies the remaining hypotheses for each result.

## Typesetting

The nine manuscripts with local sources share [squarepacking.sty](squarepacking.sty) for page geometry, typography and theorem styles. Run the following command from `papers/`. The strip-measure preprint is provided as a PDF.

```sh
latexmk -pdf *.tex
```
