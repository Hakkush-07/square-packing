# Cube and hypercube packing

How many tiles must come out of a grid before a smaller box can hold the rest? Write $s_d(N)$ for the least side of a box that holds $N$ unit $d$-cubes, and $c_d^{\ast}(k)+1$ for the fewest deletions from a grid of $k^d$ tiles that let the side shrink. The tiles may move and rotate independently, and their interiors must be disjoint. In the plane, $c_2^{\ast}(k)$ is the square-packing threshold $c^{\ast}(k)$. [Packing model](../SquarePacking/HypercubePacking/Basic.lean) · [Deletion threshold](../SquarePacking/HypercubePacking/Deficiency.lean#L36)

## Packing cubes in three dimensions

Write $c_2=c_2^{\ast}(k)$ and $c_3=c_3^{\ast}(k)$. For every integer $k\ge2$, two estimates compare the number of deletions in a square with the number in a cube.

```math
c_3\ge\left\lfloor\frac{75c_2+44}{62}\right\rfloor,
\qquad
c_3+1>\frac{39}{28}(c_2+1)-\frac{4913}{2000}.
```

The first inequality already gives $c_3\ge4$ when $c_2=3$. The second gives the larger asymptotic coefficient. Since the planar threshold grows at least as fast as a positive constant times $k^{3/8}$, dividing by $c_2$ gives

```math
\liminf_{k\to\infty}\frac{c_3^{\ast}(k)}{c_2^{\ast}(k)}\ge\frac{39}{28}.
```

| Theorem | Lean declaration |
| --- | --- |
| $s_3(22)=3$. More generally $s_3(n)=3$ for $22\le n\le27$, so $c_3^{\ast}(3)\ge5$. | [minimumSide_twenty_two](../SquarePacking/CubePacking/TwentyTwo.lean#L32) · [Full interval](../SquarePacking/CubePacking/TwentyTwo.lean#L41) · [Deletion bound](../SquarePacking/CubePacking/TwentyTwo.lean#L46) |
| Every closed unit cube in $[0,3]^3$ contains a vertex, an edge midpoint, or the centre of $[1,2]^3$. | [twenty_one_point_lemma](../SquarePacking/CubePacking/TwentyTwo/Cover.lean#L58) · [The 21 points](../SquarePacking/CubePacking/TwentyTwo/Marks.lean#L20) |
| $c_3\ge\lfloor(75c_2+44)/62\rfloor$ for every $k\ge2$. | [cStar_transfer_halfStrip](../SquarePacking/CubePacking/StrongTransfer.lean#L60) |
| $19500(c_2+1)<14000(c_3+1)+34391$ for every $k\ge2$, the integer form of the second inequality. | [cStar_transfer_onePlane](../SquarePacking/CubePacking/StrongTransfer.lean#L65) · [Maximum of both integer bounds](../SquarePacking/CubePacking/StrongTransfer.lean#L107) |
| $\liminf_{k\to\infty} c_3/c_2\ge39/28$. | [cStar_ratio_liminf](../SquarePacking/CubePacking/StrongTransfer.lean#L93) · [Eventual bound for each $\varepsilon>0$](../SquarePacking/CubePacking/StrongTransfer.lean#L87) |
| For $k\ge2$, if $c_2\ge2$ then $c_3\ge c_2+1$. | [cStar_strict_of_planar_two](../SquarePacking/CubePacking/StrongTransfer.lean#L70) |
| For $k\ge2$ and $2\le j\le k^2$, $s_2(k^2-j)=k$ implies $s_3(k^3-j-1)=k$. In particular, $s_2(k^2-3)=k$ implies $s_3(k^3-4)=k$ for $k\ge3$. | [minimumSide_cube_sub_succ_of_planar](../SquarePacking/CubePacking/StrongTransfer.lean#L75) · [Four deletions](../SquarePacking/CubePacking/StrongTransfer.lean#L81) |
| $c_3^{\ast}(k)\ge 1+\lfloor 2c_2^{\ast}(k)/3\rfloor$ for $k\ge2$. | [cStar_transfer](../SquarePacking/CubePacking.lean#L29) |
| $c_3^{\ast}(k)=\Omega(k^{3/8})$. | [cStar_three_eighths](../SquarePacking/CubePacking.lean#L46) |
| $W_3(x)\ge W_2(x)/3$ for every real $x\ge1$, where $W_d(x)$ is the least volume left uncovered at side $x$. | [minimumWaste_three_transfer](../SquarePacking/CubePacking/WastedVolume.lean#L102) |

### How the six faces enter the proof

Cut the container with a plane parallel to a wall, at distance $17/20$ from it. Every tile whose section contains a unit square contributes one square to a planar packing on that plane. The local inequality bounds each tile’s volume in the wall layer using its section area and whether it contributes such a square. The two proofs take layers of depth $1/2$ and $17/20$. Lean checks the geometric tests and verifies that they cover all orientations using 2,044 and 10,408 terminal boxes, respectively. [Local wall inequalities](../SquarePacking/CubePacking/StrongTransfer.lean#L51) · [Geometric tests](../SquarePacking/CubePacking/SixFaceSoundness.lean#L278) · [Half-strip certificate](../SquarePacking/CubePacking/SixFaceHalfStripVerified.lean#L301) · [One-plane certificate](../SquarePacking/CubePacking/SixFaceOnePlaneVerified.lean#L1311)

Sum over the six faces. An uncovered point belongs to at most two wall layers unless it lies in one of the eight corner cubes. For layer depth $s$, those corners have total volume $8s^3$. This bounds the amount of wasted volume counted more than twice and lets the planar square count control the cubic deletion threshold. [Corner count](../SquarePacking/CubePacking/SixFaceCounting.lean#L83) · [Six-face transfer](../SquarePacking/CubePacking/SixFaceTransfer.lean#L166)

To build both certificates, their geometric proofs and the resulting inequalities from the repository root, run

```sh
lake build SquarePacking.CubePacking.StrongTransfer
```

<a name="why-even-23-cubes-need-side-three"></a>

### Why 22 cubes need side three

Remove five cubes from a $3\times3\times3$ grid. The remaining 22 still need a container of side three, even when they can move and rotate independently.

![Five cubes disappear from a 3-by-3-by-3 grid, leaving 22. The central unit cube’s 21 marks appear. As a transparent unit cube moves and rotates, the marks inside it turn gold.](assets/twenty-two-cubes.gif)

Mark the eight vertices, twelve edge midpoints, and centre of the central unit cube $[1,2]^3$. Every closed unit cube inside $[0,3]^3$ contains at least one of these 21 points. For a packing in a strictly smaller container, move the tile centres apart by a common dilation. The closed tiles become disjoint and still lie inside the side-three box. Each tile then needs a different mark. This limits a strictly smaller container to 21 cubes, and the grid attains side three. [Paper](../papers/twenty-two-unit-cubes-require-a-cube-of-side-three.pdf) · [LaTeX source](../papers/twenty-two-unit-cubes-require-a-cube-of-side-three.tex) · [Lean counting argument](../SquarePacking/CubePacking/TwentyTwo.lean#L15)

The geometric proof splits according to how many coordinates of a tile centre lie outside $[1,2]$. Near an edge, a half-unit chord reaches a marked height. Near a face, a disk and a four-point section lemma capture a vertex or an edge midpoint. Lean verifies these estimates for arbitrary orthogonal orientations. [Half-unit chord](../SquarePacking/CubePacking/TwentyTwo/Sections.lean#L182) · [Four-point section](../SquarePacking/CubePacking/TwentyTwo/FourPoints.lean#L59)

To build the direct proof on its own, run

```sh
lake build SquarePacking.CubePacking.TwentyTwo
```

### Weighted marks and parallel planes

The proposed improvement to $s_3(19)=3$ uses 43 marks of total integer weight 56. Lean checks both numbers and proves that a three-unit weight bound on each tile would force $s_3(n)=3$ throughout $19\le n\le27$.

![Eight cubes disappear from a 3-by-3-by-3 grid. A transparent unit cube moves through the 43 marks, highlighting the ones it contains. The final count compares the 57 units of weight needed by 19 cubes with the 56 available.](assets/nineteen-cubes.gif)

The gold marks show two ways a tile can collect weight three, $2+1$ and $1+1+1$. A packing below side three can be moved to the side-three box with disjoint closed tiles. Nineteen such tiles would require weight at least 57. Lean also verifies the two transverse disk estimates, with radii $393/1000$ and $437/1000$, and the rectangular section estimate. The chord and orientation checks and the case analysis that assigns three units to each tile remain to be formalized. [Weighted marks and counting theorem](../SquarePacking/CubePacking/NineteenMarks.lean#L59) · [Disk estimates](../SquarePacking/CubePacking/NineteenSections.lean#L101) · [Rectangular section](../SquarePacking/CubePacking/NineteenSections.lean#L225)

A separate draft uses weighted horizontal planes at five container sizes. If each tile receives section area of weighted sum at least one, then a packing below side $k$ has at most $k^2\sum_z w_z$ tiles. The exact budgets give the following proposed intervals. [Counting theorem](../SquarePacking/CubePacking/WeightedSections.lean) · [Plane weights](../SquarePacking/CubePacking/GridPlanes.lean#L17)

| Side $k$ | Exact budget $k^2\sum_z w_z$ | Proposed range with $s_3(n)=k$ |
| --- | ---: | --- |
| 4 | 57.9392 | $58\le n\le64$ |
| 5 | 117.8950 | $118\le n\le125$ |
| 6 | 208.9152 | $209\le n\le216$ |
| 7 | 334.9052 | $335\le n\le343$ |
| 8 | 503.9104 | $504\le n\le512$ |

Lean checks all five budgets and proves the single-tile bound at every height when the second-largest absolute vertical edge component is at most $1/1000$. At each phase two successive planes miss at most one thin strip in the projected square. For larger inclinations Lean proves that the rational test on a box of parameters bounds every orientation and height in that box. The supplied C++ search terminates on 4,420,155 boxes across the five sides. A Lean certificate that covers the remaining parameter range is still needed for the five exact intervals. [Nearly level cubes](../SquarePacking/CubePacking/GridPhases.lean#L213) · [Rational box test](../SquarePacking/CubePacking/GridPlanes.lean#L215) · [Remaining condition](../SquarePacking/CubePacking/GridPhases.lean#L234)

### The earlier planar transfer at side three

![Six squares left in a 3-by-3 grid become cubes. Two full layers of nine slide underneath, giving 24 cubes in a box of side three.](assets/square-to-cube.gif)

The animation builds a 24-cube packing at side three from six planar squares. The earlier transfer also gives a lower bound for 23 cubes. Kearney and Shiu proved $s_2(6)=3$, so $c_2^{\ast}(3)\ge3$. The half-strip inequality gives $c_3^{\ast}(3)\ge\lfloor(75\cdot3+44)/62\rfloor=4$. Thus $s_3(23)=s_3(24)=3$. The transfer proof uses the published planar equality. The direct 22-cube proof gives $s_3(n)=3$ in Lean for every $22\le n\le27$. [Kearney and Shiu’s six-square theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v9i1r14) · [Lean transfer](../SquarePacking/CubePacking/StrongTransfer.lean#L81) · [Direct Lean theorem](../SquarePacking/CubePacking/TwentyTwo.lean#L41)

The same argument gives $s_3(60)=4$ from Bentz’s $s_2(13)=4$. For the family $s_3(k^3-4)=k$, the planar inputs are Kearney and Shiu for $k=3$, Bentz for $k=4,5$, and the Square Packing Atlas proof for $k\ge6$ with Hiroaki Hosono’s Lean verification of the covering certificate. These planar results are external to this repository. [Planar cases and references](https://evand.github.io/square-packing/k2m3/) · [External Lean certificate](https://github.com/evand/square-packing/blob/main/lean/VALID7.md)

At $k=2$ the earlier three-deletion equality $s_3(5)=2$ follows directly from the middle-section bound. It also follows from Hosono’s two-cube theorem $s_3(2)=2$. [Middle-section theorem](../SquarePacking/HypercubePacking/MiddleSection.lean#L193) · [Hosono’s proof](https://github.com/wand125/square-packing/blob/main/problems/cubes-n-dim/spectral/README.md)

The paper *From square packing to cube packing* proves the earlier $2/3$ transfer and its three-deletion consequence. The six-face bounds above are documented here with their Lean proofs. [Paper](../papers/from-square-packing-to-cube-packing.pdf) · [LaTeX source](../papers/from-square-packing-to-cube-packing.tex) · [Three-deletion implication](../SquarePacking/CubePacking.lean#L64)

## Asymptotic bounds in three dimensions

How much more does it cost to shrink a cubic grid than a square grid? A working manuscript gives a proof that $c_3^{\ast}(k)/c_2^{\ast}(k)\to\infty$. Lean verifies the shell construction and parts of the lower-bound argument. The analytic lower bounds are presented for independent review. For unrestricted rotations the proposed ranges, as $k\to\infty$, are

```math
\begin{aligned}
k^{13/12} &\lesssim c_3^{\ast}(k) \lesssim k^{11/8},\\
k^{3/2} &\lesssim W_3(k+\tfrac12) \lesssim k^{8/5}.
\end{aligned}
```

The lower bounds use a flux whose normal component on a tile face depends only on the normal of that face. The manuscript estimates how much flux can fail to cancel across gaps between cubes. Following a period-one phase from one wall to the opposite wall gives $W_3(L)\gtrsim L^{3/2}\operatorname{dist}(L,\mathbb Z)$ for every real $L\ge1$. [Manuscript](../papers/asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.pdf) · [LaTeX source](../papers/asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.tex)

Counting lines that cross two opposite faces of a tile gives the linear bound $c_3^{\ast}(k)+1\gtrsim k$. Together with the Lean-checked planar upper bound $c_2^{\ast}(k)=O(k^{2/5})$, this already gives $c_3^{\ast}(k)/c_2^{\ast}(k)\gtrsim k^{3/5}$. The full deficiency argument uses Serre’s compensated-integrability inequality and gives a ratio of order at least $k^{17/24}$ with Ryu’s planar upper bound. If each tile has an edge parallel to a container axis, possibly a different axis for each tile, strict compression requires $\Omega(k^{7/6})$ deletions. [Planar deficiency estimates in Lean](https://evand.github.io/square-packing/k2c/) · [Ryu’s construction](https://doi.org/10.5281/zenodo.23278927)

The upper bounds follow from a construction. Enlarge a cube of side $L$ to side $L+1$ while keeping one corner fixed. Pack each of the three new face slabs by extruding a planar packing through one unit of thickness. Fill each edge box with $\lfloor L\rfloor$ cubes and the corner with one cube. Writing $D_d(k)=c_d^{\ast}(k)+1$, the resulting count and its left limit at an integer give

```math
\begin{aligned}
W_3(L+1)&\le W_3(L)+3W_2(L)+3(L-\lfloor L\rfloor) &&(L\ge0),\\
D_3(k+1)&\le D_3(k)+3D_2(k)+3 &&(k\ge1).
\end{aligned}
```

Summing the first inequality gives $W_3(L)=O(L^{8/5})$ from the planar waste exponent $3/5$. Summing the second gives $c_3^{\ast}(k)=O(k^{11/8})$ using Ryu’s planar exponent $3/8$, or $O(k^{7/5})$ using the Lean-checked planar exponent $2/5$. Both improve the exponent in Karimi’s $O(k^{3/2})$ construction. [Bui](https://arxiv.org/abs/2508.04603v2) · [McClenagan](https://arxiv.org/abs/2602.01484) · [Ryu](https://doi.org/10.5281/zenodo.23278927) · [Karimi](https://www.preprints.org/manuscript/202611.0598)

### Lean verification of the cubic asymptotics

| Result | What Lean verifies |
| --- | --- |
| The shell inequalities for $M_3$, $W_3$, and $D_3$ | An explicit packing by rotated slabs, edge rows, and a corner cube proves the finite recurrences. [Construction and count](../SquarePacking/CubePacking/Asymptotics/Shell.lean#L169) |
| Cubic upper exponents | A planar upper exponent $a\ge0$ gives cubic exponent $1+a$, both for waste at arbitrary real sides and for the strict deletion count. The port of Daniel’s staircase proof discharges the planar $2/5$ input, so $c_3^{\ast}(k)=O(k^{7/5})$ is unconditional here. The $11/8$ deficiency and $8/5$ waste upper bounds still have planar hypotheses. [Verified cubic $7/5$ bound](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L73) · [Waste](../SquarePacking/CubePacking/Asymptotics/ShellBounds.lean#L44) · [Deficiency](../SquarePacking/CubePacking/Asymptotics/ShellBounds.lean#L94) |
| Junctions in an exact tiling | At any point with a tiled neighborhood, at most two orientation frames occur. If there are two, they share an axis and occupy opposite tangent half-spaces. For a test supported where the uncovered volume is zero, every odd face-normal flux cancels exactly. [Junction classification](../SquarePacking/CubePacking/Asymptotics/ConservationLimits.lean#L163) · [Zero-waste conservation](../SquarePacking/CubePacking/Asymptotics/ExactConservation.lean#L202) |
| Local flux at small positive waste | For a fixed kernel and any $\varepsilon>0$, some $\delta>0$ makes the absolute smoothed angular divergence smaller than $\varepsilon$ whenever the surrounding window contains less than $\delta$ uncovered volume. The threshold is uniform over packings and window locations, including at container walls. At a regular limiting face contact the tested flux is $O(w)$ in the nearby waste $w$, uniformly over normalized weights and tests. [Uniform kernel estimate](../SquarePacking/CubePacking/Asymptotics/LocalAngularLimit.lean#L99) · [Matching of opposing faces](../SquarePacking/CubePacking/Asymptotics/FaceContact.lean#L279) · [Linear estimate at a face contact](../SquarePacking/CubePacking/Asymptotics/FaceConservation.lean#L205) |
| Estimates used at a single-frame junction | On a square of four octant labels, the product of the two transverse tilts is bounded by the sum of the four face-normal mismatches. If a horizontal section contains an uncovered gap between two straight lines over a segment of length $2r$, with slope difference at least $t$, then it has uncovered area at least $2r^2t$. The total waste bounds $2r^2t$ times the measure of all such heights. [Four-frame estimate](../SquarePacking/CubePacking/Asymptotics/FaceContact.lean#L366) · [Sectional area](../SquarePacking/CubePacking/Asymptotics/MixedSliceGeometry.lean#L99) · [Volume over all exposed heights](../SquarePacking/CubePacking/Asymptotics/MixedSliceGeometry.lean#L154) |
| Contacts across a two-frame junction | The positive-area overlaps of the two transverse quadrant partitions form a connected graph. When the corresponding relative face interiors meet, their separating normals all agree up to a constant times the waste in one surrounding ball. [Connectedness](../SquarePacking/CubePacking/Asymptotics/TwoFrameContacts.lean#L134) · [Propagation of face matching](../SquarePacking/CubePacking/Asymptotics/TwoFrameContacts.lean#L192) |
| Complete chords of one rotated cube | If $a$ is the largest absolute coordinate of the vertical in the tile frame and $b,c$ are the other two, the projected area is $a(1-b/a)(1-c/a)$. Lean also bounds the volume in partial chords and the excess length of complete chords. [Projection formula](../SquarePacking/CubePacking/Asymptotics/CompleteChords.lean#L249) · [Chord costs](../SquarePacking/CubePacking/Asymptotics/CompleteChords.lean#L261) |
| Counting selected lines | At most $k-1$ complete chords meet each vertical line of a strict packing. Two transverse sets of length at least $3k/4$ give a selected area of at least $k^2/16$ after intersection with the middle halves. Its area is bounded by the integer-box waste plus the partial-chord and excess-length contributions on those lines. [Selected area](../SquarePacking/CubePacking/Asymptotics/SelectedChords.lean#L70) · [Counting inequality](../SquarePacking/CubePacking/Asymptotics/SelectedChords.lean#L188) |
| Linear deficiency and the cubic-to-planar ratio | Given local conservation for a single angular weight, convolution, integration by parts, and the chord count give linear deficiency. The verified planar staircase then gives a ratio of at least a constant times $k^{3/5}$. [Chord count](../SquarePacking/CubePacking/Asymptotics/ChordCount.lean#L104) · [Angular first moment](../SquarePacking/CubePacking/Asymptotics/AngularMoment.lean) · [Ratio bound](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L120) |
| Boundary phase and wasted volume | The exterior cubes preserve the uncovered volume. Their opposite traces have integrated difference $L^2(e^{2\pi iL}-1)$. Given the bound on the transported phase, Lean proves $W_3(L)\gtrsim L^{3/2}\operatorname{dist}(L,\mathbb Z)$ and its half-integer specialization. [Exterior grid](../SquarePacking/CubePacking/Asymptotics/Exterior.lean) · [Tilewise transport](../SquarePacking/CubePacking/Asymptotics/TilePhase.lean) · [Phase optimization](../SquarePacking/CubePacking/Asymptotics/PhaseBound.lean#L58) |
| A common container direction | If every cube has an edge parallel to the same container axis, a packing of $N$ cubes at side $L$ satisfies $N\le\lfloor L\rfloor L^2$. At half-integers its wasted volume is at least $L^2/2$, and packing below an integer $k$ requires at least $k^2$ deletions. These bounds hold for every packing in this class. [Half-integer waste](../SquarePacking/CubePacking/Asymptotics/CommonAxis.lean#L68) · [Strict deletion count](../SquarePacking/CubePacking/Asymptotics/CommonAxis.lean#L80) |
| Tensor and deficiency estimates | Lean verifies the tile tensor’s determinant, positivity, and vanishing mixed entries for locally axial tiles. The selected-line estimates imply the $13/12$ and $7/6$ lower exponents. Combining the first with the respective planar upper bounds gives the ratio exponents $41/60$ and $17/24$. [Tile tensor](../SquarePacking/CubePacking/Asymptotics/NormalTensor.lean) · [Counting estimates](../SquarePacking/CubePacking/Asymptotics/CountingBounds.lean#L111) · [Ratio estimates](../SquarePacking/CubePacking/Asymptotics/Consequences.lean#L84) |

For $c_3^{\ast}(k)/c_2^{\ast}(k)\to\infty$, the missing step is a uniform bound $Cw$ at multiple-face junctions. Lean fixes a smooth kernel of mass one supported on $[-2,2]^3$ and a surrounding window of radius six in the maximum norm. Compactness gives a threshold $\delta(\varepsilon)$ for this kernel at every window location. The ratio argument needs $\delta(\varepsilon)$ proportional to $\varepsilon$. This is where the single-frame mixed-slice estimate and the two-frame junction argument in Section 3 enter. The $3/2$ wasted-volume bound also needs control of transported phases. The $13/12$ and locally axial $7/6$ deletion bounds need the compensated-integrability and energy estimates that bound the chord contributions in Sections 6–8. [Uniform small-waste estimate for this kernel](../SquarePacking/CubePacking/Asymptotics/WindowCriterion.lean#L57) · [Ratio from the linear estimate in the same window](../SquarePacking/CubePacking/Asymptotics/WindowCriterion.lean#L66)

A further draft uses local conservation to propose $W_3(L)\gtrsim k^{11/10}$ for every $k-1/2\le L<k$, and hence $c_3^{\ast}(k)\gtrsim k^{11/10}$. Its small-angle and compensated-integrability estimates still need Lean proofs. A separate construction uses Ryu’s geometric lemmas to propose leading constants below $25.75$ for $D_2(k)/k^{3/8}$ and $38.62$ for $D_3(k)/k^{11/8}$ in the limit superior. Those constants also remain to be verified.

## Packing hypercubes in arbitrary dimension

```math
s_d(k^d-1)=k \qquad(d,k\ge2).
```

Removing one tile from the regular grid gives the upper bound. For the lower bound, a strip measure counts tile volume between two parallel hyperplanes and gives half weight to the sections on those planes. When $k\ge3$ the resulting count allows at most $k^d-2$ tiles in a strictly smaller box. When $k=2$ a single middle section suffices. [Strip estimates](../SquarePacking/HypercubePacking/OneDeletion.lean#L75) · [Middle-section estimate](../SquarePacking/HypercubePacking/MiddleSection.lean#L126)

The transfer to higher dimensions uses a two-dimensional slice near a square face of the container. Nearly aligned tiles supply unit squares in that slice. The proof bounds the excess section area using the uncovered volume near the walls. This compares $W_d(x)=x^d-M_d(x)$ with $W_2(x)$, where $M_d(x)$ is the maximum number of tiles that fit at side $x$. As $x$ approaches $k$ from below, the wasted volume tends to the first deletion count that permits a smaller side. [Local estimates on the slice](../SquarePacking/HypercubePacking/DimensionTransfer.lean#L19) · [From local estimates to waste](../SquarePacking/HypercubePacking/FaceTransfer.lean#L176)

| Theorem | Lean declaration |
| --- | --- |
| $s_d(k^d-1)=k$ for integers $d,k\ge2$. At side two, $c_d^{\ast}(2)\ge 2^d-\lceil(1+\sqrt2)2^{d-2}\rceil$. | [minimumSide_pow_sub_one](../SquarePacking/HypercubePacking/OneDeletion.lean#L100) · [cStar_two_lower](../SquarePacking/HypercubePacking/MiddleSection.lean#L179) |
| For each $d\ge2$ there is a $C_d>0$ such that $W_d(x)\ge C_dW_2(x)$ for every real $x\ge1$. One may take $C_2=1$ and $C_3=1/3$. | [minimumWaste_transfer](../SquarePacking/HypercubePacking.lean#L116) · [Planar identity](../SquarePacking/HypercubePacking/Plane.lean#L138) · [Cubic coefficient](../SquarePacking/HypercubePacking.lean#L53) |
| For each $d\ge2$ there is an $a_d>0$ such that $c_d^{\ast}(k)\ge1+\lfloor a_dc_2^{\ast}(k)\rfloor$ for every $k\ge2$. One may take $a_d=C_d/2$, and $a_3=2/3$ works in this finite bound. | [cStar_transfer](../SquarePacking/HypercubePacking.lean#L139) · [Choice of coefficient](../SquarePacking/HypercubePacking.lean#L76) · [Dimension three](../SquarePacking/HypercubePacking.lean#L45) |
| $\lim_{x\uparrow k}W_d(x)=c_d^{\ast}(k)+1$ for all integers $d,k\ge1$. | [tendsto_minimumWaste_left_cStar](../SquarePacking/HypercubePacking/Deficiency.lean#L141) |

For each fixed $d\ge2$, the new planar estimate also gives $W_d(k-\delta)\ge c_d k^{3/8}$ for all sufficiently large $k$ and every $0<\delta\le1/2$. [Uniform bound below an integer](../SquarePacking/HypercubePacking.lean#L199)

In each fixed dimension $d\ge2$ these comparisons give $W_d(k+\tfrac12)=\Omega_d(k^{3/5})$ and $c_d^{\ast}(k)=\Omega_d(k^{3/8})$. In particular, removing any fixed number of tiles still requires side $k$ for all sufficiently large $k$. [Half-integer bound](../SquarePacking/HypercubePacking.lean#L147) · [Deletion growth](../SquarePacking/HypercubePacking.lean#L176) · [Fixed deletions](../SquarePacking/HypercubePacking.lean#L186)

### Growth as the dimension increases

Fix an integer $k\ge2$ and let $A_d(k)$ be the largest number of unit $d$-cubes that fit at some side strictly below $k$. Products multiply the counts, so Fekete’s lemma gives a limit $\rho_k=\lim_{d\to\infty}A_d(k)^{1/d}$. Every individual dimension supplies a lower bound $A_d(k)^{1/d}\le\rho_k$. The same limit-existence result holds for optimal counts at every fixed real side $x\ge1$. [Product of rotated packings](../SquarePacking/HypercubePacking/Product.lean) · [Growth-rate theorems](../SquarePacking/HypercubePacking/DimensionLimit.lean#L90)

At side two, Lean also proves $\rho_2=1$ if and only if $s_d(2)=2$ in every positive dimension. The draft’s quantitative estimates $A_d(2)\le2^d e^{-d/500}$ and $A_d(k)\le k^d e^{-\eta_k\sqrt d}$ for fixed $k\ge2$ still require its simultaneous-section and concentration arguments. [Side-two characterization](../SquarePacking/HypercubePacking/DimensionLimit.lean#L104)

The dimension-transfer and deletion proofs appear in *From square packing to hypercube packing*. [Paper](../papers/from-square-packing-to-hypercube-packing.pdf) · [LaTeX source](../papers/from-square-packing-to-hypercube-packing.tex) · [Lean theorems](../SquarePacking/HypercubePacking.lean) · [Repository verification instructions](../README.md#verify-the-proofs)
