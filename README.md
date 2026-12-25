# Square Packing

*Hakan Karakuş*

[Research papers](papers/README.md) · [Lean library](docs/lean.md) · [Verification guide](docs/verification.md)

This collection studies how tightly unit squares, cubes and higher-dimensional hypercubes can be packed when each tile is free to rotate. It gives exact minimum box sizes for a range of tile counts, estimates the space left uncovered in large boxes, and bounds how many tiles must be removed from a grid before the rest can fit in a smaller box. It also uses sets of points that meet every placement of a tile to rule out packings and studies how sparse such sets can be in large regions.

## Results

| Subject | What you’ll find |
|---|---|
| [Square packing](results/square-packing.md) | $W(k+1/2)=\Theta(k^{3/5})$, $c^{\ast}(k)=\Theta(k^{3/8})$, the sharp $25/4$ minimum from side $6.5$, grid thresholds, [narrow rectangles](results/square-packing.md#narrow-rectangles), local rigidity and [smaller Göbel packings](results/goebel-packings.md) |
| [Orientations and tilt](results/orientations.md) | Waste with one, two or three orientations, thresholds near integer sides and the number of tiles that must turn |
| [Finite cube packings](results/finite-cube-packing.md) | A proposed computer-assisted proof of $s_3(n)=3$ for $16\le n\le27$, small counts and exact intervals for every integer side from four onward |
| [Cubic asymptotics](results/cubic-asymptotics.md) | Wasted volume at real side lengths, the cost of shrinking a cubic grid, and finite transfers from squares |
| [Hypercube packing](results/hypercube-packing.md) | $s_d(k^d-1)=k$ for $d,k\ge2$, common balls, two tiles and growth with dimension |
| [Unavoidable sets](results/unavoidable-sets.md) | The jump from eight to eleven marks, finite thresholds, fractional weights and their consequences for packings |
| [Piercing density](results/piercing-density.md) | $\rho_2=2/\sqrt3$ for squares in every orientation, the optimal periodic arrangement and higher-dimensional bounds |
| [Related problems](results/related-problems.md) | Sloping walls, grid extensions, covering measures and lattice repairs |

Here $s_d(n)$ is the least side needed for $n$ unit hypercubes, $W(x)$ is the minimum wasted area in a square of side $x$, and $c^{\ast}(k)+1$ is the fewest deletions that let a square grid shrink. Tiles may rotate independently and touch at their boundaries.

The subject pages distinguish theorems, computer-assisted proofs and working arguments under review. Each page also explains which steps are formalized in Lean and where a proof uses external calculations or other mathematical inputs.

## Verify the proofs

[Build and audit Lean proofs](docs/verification.md#lean-proofs) · [Run the external checks](docs/verification.md#external-computation) · [Regenerate certificates](verification/generators/README.md)

## Papers and citations

[Manuscripts and LaTeX sources](papers/README.md) · [BibTeX](papers/citations.bib) · [Software citation](CITATION.cff)

ChatGPT assisted in developing the mathematical argument. Codex assisted with the Lean formalization.

## Licenses

The original Lean source, verification scripts, and build configuration use the [Apache License 2.0](LICENSE). Third-party MIT notices accompany [Evan Daniel’s Lean proofs](vendor/evand/README.md) and [H. Hosono’s work on two hypercubes](verification/external/dimension-seven/Hosono-MIT-LICENSE). The [square certificate sources and notices](verification/external/square-packing/PROVENANCE.md) cover Hosono’s measures, Joost de Winter’s checker and constructions, and the Squares Project data. The [Göbel packing credits](verification/external/goebel/README.md#sources-and-licenses) document the adapted 972-square layout and the 38 comparison layouts under CC BY 4.0. The eight-deletion checks include [MIT notices for asa.jp and Joost de Winter](verification/external/eight-deletions/README.md#sources) and [credits for the selector fields derived from Poojan Vachharajani’s table](verification/external/eight-deletions/selectors/NOTICE). The [six-deletion verifier](verification/external/six-deletions/README.md#sources-and-licenses) includes Vachharajani’s line data and de Winter’s finite certificates. The [seven-deletion checks](verification/external/seven-deletions/README.md#sources-and-licenses) adapt de Winter’s MIT-licensed verifier.

Hakan Karakuş licenses the manuscripts in `papers/` and their included sources, this README, the original Markdown documents in `results/`, `docs/`, `papers/` and `verification/`, and the original figures and animations under [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0).
