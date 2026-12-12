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
| $s_3(19)=3$. More generally $s_3(n)=3$ for $19\le n\le27$, so $c_3^{\ast}(3)\ge8$. | [minimumSide_nineteen](../SquarePacking/CubePacking/Nineteen.lean#L28) · [Full interval](../SquarePacking/CubePacking/Nineteen.lean#L31) · [Deletion bound](../SquarePacking/CubePacking/Nineteen.lean#L35) |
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

The geometric proof splits according to how many coordinates of a tile centre lie outside $[1,2]$. Near an edge, a half-unit chord reaches a marked height. Near a face, a disk and a four-point section lemma capture a vertex or an edge midpoint. Lean verifies these estimates for arbitrary orthogonal orientations. [Half-unit chord](../SquarePacking/CubePacking/TwentyTwo/Sections.lean#L224) · [Four-point section](../SquarePacking/CubePacking/TwentyTwo/FourPoints.lean#L59)

To build the direct proof on its own, run

```sh
lake build SquarePacking.CubePacking.TwentyTwo
```

<a name="weighted-marks-and-parallel-planes"></a>

### Why 19 cubes need side three

Removing eight cubes from the grid still leaves **$s_3(19)=3$**. The animation shows the 43-mark proof. Each closed tile collects at least three units of weight. A packing below side three would give disjoint closed tiles, so 19 tiles would need at least $57$ units. The marks supply only $56$. [Disjoint tiles](../SquarePacking/CubePacking/Normalization.lean#L18) · [Weight per tile](../SquarePacking/CubePacking/Nineteen.lean#L12) · [Counting argument](../SquarePacking/CubePacking/NineteenMarks.lean#L58)

![Eight cubes disappear from a 3-by-3-by-3 grid. A transparent unit cube moves through the 43 marks, highlighting the ones it contains. The final count compares the 57 units of weight needed by 19 cubes with the 56 available.](assets/nineteen-cubes.gif)

The proof also works after dropping the container centre. Measure coordinates from that centre and take all sign choices and coordinate permutations of each point below.

| Mark | Representative | Number | Weight per mark |
| --- | --- | ---: | ---: |
| Face centre | $(1/2,0,0)$ | 6 | 1 |
| Shifted vertex | $(3/5,3/5,1/2)$ | 24 | 1 |
| Edge midpoint | $(1/2,1/2,0)$ | 12 | 2 |

These 42 marks have weight $54$. The gold points in the animation illustrate the two ways of collecting three units.

- **$2+1$.** A tile containing an edge midpoint also contains a light mark, either a face centre or a shifted vertex. In the last orientation case, missing two shifted vertices forces the face centre into the tile. Lean checks a subdivision into 2,481 boxes using exact arithmetic. The [generator](../verification/seventeen_orientation.py) proposes the cuts. Lean proves [coverage](../SquarePacking/CubePacking/Seventeen/Orientation/Verified.lean#L352), [validity of the bounds](../SquarePacking/CubePacking/Seventeen/Orientation/Sound.lean#L126) and the [geometric implication](../SquarePacking/CubePacking/Seventeen/Orientation/Cover.lean#L79).
- **$1+1+1$.** A tile missing all edge midpoints contains either three shifted vertices at one corner or a face centre on each axis. The central case uses four segments joining two face centres to two edge midpoints. The point three-eighths of the way along each segment lies in the inscribed ball under the assumed misses. This forces four distinct violated coordinate constraints in three dimensions. [Corner case](../SquarePacking/CubePacking/Seventeen/Corner.lean#L75) · [Distance estimate](../SquarePacking/CubePacking/Seventeen/Segment.lean#L31) · [Central case](../SquarePacking/CubePacking/Seventeen/Central.lean#L79)

Lean proves both [the 42-mark covering theorem](../SquarePacking/CubePacking/Seventeen/Classification.lean#L95) and [the bound of 18 tiles below side three](../SquarePacking/CubePacking/Nineteen.lean#L17) unconditionally. The proof uses the [disk estimates](../SquarePacking/CubePacking/NineteenSections.lean#L101), [rectangular section](../SquarePacking/CubePacking/NineteenSections.lean#L225), [unit chord](../SquarePacking/CubePacking/Seventeen/Chord.lean#L126) and [shifted chord](../SquarePacking/CubePacking/Seventeen/Shifted.lean#L68).

### The corner patch

A tile that misses every edge midpoint and has a centre coordinate of absolute value at least $1/2$ occupies a corner. Reflect the centre into the positive octant. Lean proves that the tile contains the following square and its two coordinate permutations.

```math
[1/2,31/40]^2\times\{1/2\}.
```

The [corner-patch theorem](../SquarePacking/CubePacking/Seventeen/Patch.lean#L14) follows by convexity from seven vertices. A [chord estimate](../SquarePacking/CubePacking/TwentyTwo/Sections.lean#L187) with length $2(\sqrt2-1)$ handles the three vertices adjacent to the shared corner. The opposite vertices require two additional arguments.

- With two small centre coordinates, missing the vertex and both nearby edge midpoints would violate three distinct facet constraints. A weighted sum rules this out. Lean checks [6,962 regions](../SquarePacking/CubePacking/Seventeen/Patch/Triangle/Verified.lean) and the [passage from the weights to the geometric conclusion](../SquarePacking/CubePacking/Seventeen/Patch/Triangle.lean#L26).
- With one small coordinate, the segment from a midpoint to the opposite vertex is oblique. Eliminating the longitudinal coordinate gives [two inequalities for the direction cosines](../SquarePacking/CubePacking/Seventeen/Patch/Oblique/Scalar.lean). Lean verifies the polynomial identities and [Bernstein coefficients](../SquarePacking/CubePacking/Seventeen/Patch/Oblique/Tree.lean) on 67 regions.

The [triangle generator](../verification/seventeen_triangle.py) and [oblique generator](../verification/seventeen_oblique.py) propose the certificates. The Lean build checks them without running Python.

### Eighteen cubes and equality in the count

Eighteen tiles would use exactly $18\cdot3=54$ units. Lean proves that every mark is used and every tile receives exactly three units. Six tiles miss all edge midpoints. At least one corner has its three shifted marks split among three different tiles. Each such tile takes the midpoint of its corresponding edge, so two adjacent corners cannot both split. [Equality](../SquarePacking/CubePacking/Eighteen.lean#L31) · [Six tiles](../SquarePacking/CubePacking/Eighteen.lean#L66) · [Split corner](../SquarePacking/CubePacking/Eighteen.lean#L88) · [Adjacent corners](../SquarePacking/CubePacking/Eighteen.lean#L137)

**The Lean result for $s_3(18)=3$ is conditional.** The only remaining hypothesis is the [moving-point lemma](../SquarePacking/CubePacking/Seventeen/Motion.lean#L57). Given this lemma, Lean proves that moving three points around a corner in the two cyclic orders forces incompatible ownership. [Two motions](../SquarePacking/CubePacking/Seventeen/Motion.lean#L118) · [Conditional minimum side](../SquarePacking/CubePacking/Eighteen.lean#L185)

For the split-corner test, write $x\ge y\ge z\ge0$ for the sorted absolute centre coordinates relative to the container centre. The direction of the assigned edge has coordinate $z$. If the smaller transverse coordinate is below $0.4$, the two disk estimates restrict the remaining test to

```math
x>0.5,\qquad 0.34<y<0.4,\qquad 0\le z<0.194.
```

This reduction holds for both 18 and 17 cubes. It uses the absence of the other two assigned shifts and the exclusion of the patch at the opposite end of the edge. [Disk inequalities](../SquarePacking/CubePacking/Seventeen/Split.lean#L169) · [Centre bounds](../SquarePacking/CubePacking/Seventeen/Split.lean#L202)

Lean now proves the [split-corner test](../SquarePacking/CubePacking/Seventeen/Transverse.lean#L147) throughout this range. Both probes belong to the tile at every distance from $0$ to $2/25$. If a probe is missed, so is the point one unit below it, which lies in the opposite patch. The two misses contradict a [vertical chord estimate](../SquarePacking/CubePacking/Seventeen/Transverse/Chord.lean#L100). To prove that estimate, the [search program](../verification/seventeen_transverse.py) proposes nonnegative weights for the wall and missed-point inequalities. Lean checks [191 regions across 12 cases](../SquarePacking/CubePacking/Seventeen/Transverse/Verified.lean) with integer arithmetic and proves [why the inequalities hold throughout each region](../SquarePacking/CubePacking/Seventeen/Transverse/Sound.lean).

### Seventeen cubes and the 42 marks

Can the remaining cubes fit in a smaller box after ten are removed from a $3\times3\times3$ grid? The proposed result is $s_3(17)=3$. **The Lean proof assumes the moving-point lemma and six local statements about tiles in the five-tile case.** The same hypotheses give $s_3(n)=3$ for $17\le n\le27$ and $c_3^{\ast}(3)\ge10$. [Minimum side](../SquarePacking/CubePacking/Seventeen.lean#L30) · [Full interval](../SquarePacking/CubePacking/Seventeen.lean#L41) · [Deletion bound](../SquarePacking/CubePacking/Seventeen.lean#L47)

The 42 marks leave three units of weight beyond the $51$ required by 17 tiles. Let $m$ count the tiles missing every edge midpoint. Each of these uses at least three light marks. Each of the other tiles needs a light mark and an edge midpoint. Lean therefore proves the following restrictions unconditionally.

```math
17+2m\le30,\qquad 17-m\le12,\qquad m\in\{5,6\}.
```

For $m=5$, the other twelve tiles each contain a different edge midpoint. For $m=6$, the other eleven tiles can use at most one extra light mark between them. With at most two light marks and no face centre, Lean pairs a shifted mark with its edge midpoint. If the only two light marks are face centres and the tile has just one midpoint, one of those faces contains that midpoint. [Count](../SquarePacking/CubePacking/Seventeen/Count.lean#L71) · [Twelve owners](../SquarePacking/CubePacking/Seventeen/Accounting.lean#L111) · [Incident pair](../SquarePacking/CubePacking/Seventeen/SixChoice.lean#L45) · [Two face centres](../SquarePacking/CubePacking/Seventeen/Roles.lean#L41)

#### Opposite edges of a face

Suppose a tile contains a face centre as its only light mark. Choose two opposite edges of that face. If the tile misses both midpoints, Lean proves that it meets a short segment on one of those edges or a parallel segment displaced outwards by $1/10$. With the face centre at $(1/2,0,0)$, the four possible segments are

```math
\{(1/2,t,\pm1/2):|t|\le 7/40\},\qquad
\{(3/5,t,\pm1/2):|t|\le 93/500\}.
```

The [face test](../SquarePacking/CubePacking/Seventeen/FaceTest.lean#L18) uses a [377-node subdivision](../SquarePacking/CubePacking/Seventeen/FaceTest/Inner.lean#L44) near the container centre. The key case farther out compares two vertical lines separated by $207/500$. If the tile misses both shifted marks on one line, the unit chord test on the other line forces a hit at height $1/2$ or $-1/2$. Lean checks [576 regions](../SquarePacking/CubePacking/Seventeen/FaceTest/Verified.lean) and proves the [chord implication](../SquarePacking/CubePacking/Seventeen/FaceTest/Paired.lean#L46). The [certificate generator](../verification/seventeen_face.py) is optional.

Conversely, a tile assigned to an edge by its only light mark, a shifted vertex, [covers both segments](../SquarePacking/CubePacking/Seventeen/EdgeSegments.lean#L65) at that edge. This proof combines the corner chord estimates with [101 regions](../SquarePacking/CubePacking/Seventeen/EdgeSegments/Verified.lean) proposed by a [second generator](../verification/seventeen_segments.py). Disjointness therefore [rules out the two opposite edge assignments](../SquarePacking/CubePacking/Seventeen/Six.lean#L60). Only the moving-point lemma remains in the [reduction to five tiles missing the midpoints](../SquarePacking/CubePacking/Seventeen/Six.lean#L116).

#### Five tiles missing every midpoint

If a tile contains exactly one edge midpoint, no shifted mark and at most one face centre, Lean proves the [face assignment](../SquarePacking/CubePacking/Seventeen/Roles.lean#L58) using the same face test.

Lean also proves the [corner extension](../SquarePacking/CubePacking/Seventeen/Extend.lean#L38) used in the five-tile case. In the reflected coordinates above, if the corner tile misses $(1/5,1/2,1/2)$, it contains $(257/250,1/2,1/2)$. The [chord estimate](../SquarePacking/CubePacking/Seventeen/Patch/Long.lean#L38) allows one transverse offset of up to $1/5$. Its length $207/250$ is exactly the distance between these two points. The oblique generator supplies 52 additional regions for this estimate.

#### Scope of verification

The [conditional theorem](../SquarePacking/CubePacking/Seventeen.lean#L30) takes two explicit hypotheses, [MotionTest](../SquarePacking/CubePacking/Seventeen/Motion.lean#L57) and [FiveGeometry](../SquarePacking/CubePacking/Seventeen/Relay.lean#L57). The table identifies the related calculations in the separate `cube17` manuscript bundle.

| Lean hypothesis | Geometric claim | Related external checks |
| --- | --- | --- |
| [MotionTest](../SquarePacking/CubePacking/Seventeen/Motion.lean#L57) | At every time a tile with large transverse coordinates contains at least one of two moving points. | `cube18/moving.cpp` for the main orientation range. The nearly horizontal case has a separate analytic proof in `cube18/flat.tex`. |
| [RoleGeometry.assign](../SquarePacking/CubePacking/Seventeen/Roles.lean#L14) | Choose a corner or face for an edge tile with a shifted mark, after excluding the exceptional assignments. | `shield.cpp`, `fork.cpp`, `junction.cpp`, `innerFW.py`, `trans.cpp`, `mixed.cpp` |
| [FiveGeometry.cross](../SquarePacking/CubePacking/Seventeen/Relay.lean#L59) | The extended patch at the opposite corner forces an additional point into the edge tile. | `chord828.py`, `edgefull.cpp` |
| [FiveGeometry.four](../SquarePacking/CubePacking/Seventeen/Relay.lean#L18), [near and far](../SquarePacking/CubePacking/Seventeen/Relay.lean#L62) | Propagate ownership of points one fifth of a unit from an edge midpoint. | `shifted.py`, `relay.cpp`, `propagateW.cpp` |
| [FiveGeometry.eff](../SquarePacking/CubePacking/Seventeen/Relay.lean#L67) | Exclude two configurations involving a second face centre. | `eff.cpp` |

The bundle’s `bash verify.sh` runs the external checks and compares two enumerations. Its output does not enter the Lean build. The geometric reductions to those checks, including the choice of forbidden points and the treatment of limiting orientations, still require mathematical review.

Lean checks the [reduction by cube symmetries](../SquarePacking/CubePacking/Seventeen/Views.lean#L77) and proves that no assignment of edges to corners and faces satisfies all the rules. The [finite contradiction](../SquarePacking/CubePacking/Seventeen/Obstructions.lean#L26) uses 41,041 resolution steps checked by the Lean kernel. The [trace generator](../verification/seventeen.py) is optional. To build the three proofs with the hypotheses described above, run

```sh
lake build SquarePacking.CubePacking.Nineteen SquarePacking.CubePacking.Eighteen SquarePacking.CubePacking.Seventeen
```

### Weighted parallel planes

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

### Wasted volume at real side lengths

Let $W_3(L)$ be the least volume left uncovered by unit cubes in a cube of side $L$. A direct construction gives the **unconditional, Lean-verified upper bound**

```math
W_3(L)\le C L^{3/2}\qquad (L\ge1).
```

For $N\ge1$, the same construction leaves at most $CN^{3/2}$ uncovered in every rectangular box with all three side lengths in $[N,2N]$. Each tile has an edge parallel to some container axis. The direction can vary from tile to tile. This freedom matters at half-integers, where a single direction common to all tiles forces waste of at least $L^2/2$. [Box theorem](../SquarePacking/CubePacking/CubicWaste.lean#L36) · [Tile orientations](../SquarePacking/CubePacking/CubicWaste.lean#L74) · [Common direction](../SquarePacking/CubePacking/Asymptotics/CommonAxis.lean#L68)

**How the packing adjusts to the height.** First allow one face of the box to slope and take unit-thick slices across it. Each slice has a slightly different usable height. In a strip with fixed sloping walls, start with ordinary rows and finish with tilted columns. Changing one row from tilted to ordinary raises the top by $1-\cos\theta$. At height scale $H$ the angle is chosen so this step lies between $2/H$ and $3/H$, while both arrangements fit an integer number of tiles across the strip. Each slice can now adjust its height without moving the walls. [Choosing the tilt](../SquarePacking/CubePacking/CubicWaste/Tilt.lean#L41) · [Adjustable strip](../SquarePacking/CubePacking/CubicWaste/Strip.lean#L79)

The two ends left by the strip have opposite slopes. Counting them together cancels the slope terms. Integer cuts split off smaller pieces with one sloping face, and a grid fills the final narrow ends. A second subdivision removes the requirement that two lengths be integers. This construction uses no planar packing bound. [End regions](../SquarePacking/CubePacking/CubicWaste/Subdivision.lean#L149) · [One sloping face](../SquarePacking/CubePacking/CubicWaste/Roof.lean#L152) · [Real side lengths](../SquarePacking/CubePacking/CubicWaste/Boxes.lean#L142)

**What remains conditional.** The earlier working manuscript follows a period-one phase between opposite walls to obtain $W_3(L)\gtrsim L^{3/2}\operatorname{dist}(L,\mathbb Z)$. Lean proves the implication from the [boundary phase estimate](../SquarePacking/CubePacking/Asymptotics/PhaseBound.lean#L18). That estimate remains unproved in Lean. With it, the two bounds give

```math
W_3(k+r)=\Theta_r(k^{3/2})\quad (0<r<1\text{ fixed}),\qquad
W_3(k+\tfrac12)=\Theta(k^{3/2}).
```

### The shell construction and strict compression

How much more does it cost to shrink a cubic grid than a square grid? The working manuscript argues that $c_3^{\ast}(k)/c_2^{\ast}(k)\to\infty$ and gives the range $k^{13/12}\lesssim c_3^{\ast}(k)\lesssim k^{11/8}$. Its lower bounds use a flux whose normal component on a tile face depends only on the face normal. The question is how much flux can fail to cancel across gaps between cubes. Lean verifies parts of the lower-bound argument, as detailed below. [Manuscript](../papers/asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.pdf) · [LaTeX source](../papers/asymptotic-bounds-for-deficiency-and-wasted-volume-in-cube-packing.tex)

Counting lines that cross two opposite faces of a tile gives the linear bound $c_3^{\ast}(k)+1\gtrsim k$. Together with the Lean-checked planar upper bound $c_2^{\ast}(k)=O(k^{2/5})$, this already gives $c_3^{\ast}(k)/c_2^{\ast}(k)\gtrsim k^{3/5}$. The full deficiency argument uses Serre’s compensated-integrability inequality and gives a ratio of order at least $k^{17/24}$ with Ryu’s planar upper bound. If each tile has an edge parallel to a container axis, possibly a different axis for each tile, strict compression requires $\Omega(k^{7/6})$ deletions. [Planar deficiency estimates in Lean](https://evand.github.io/square-packing/k2c/) · [Ryu’s construction](https://doi.org/10.5281/zenodo.23278927)

The manuscript’s shell construction enlarges a cube of side $L$ to side $L+1$ while keeping one corner fixed. Pack each of the three new face slabs by extruding a planar packing through one unit of thickness. Fill each edge box with $\lfloor L\rfloor$ cubes and the corner with one cube. Writing $D_d(k)=c_d^{\ast}(k)+1$, the resulting count and its left limit at an integer give

```math
\begin{aligned}
W_3(L+1)&\le W_3(L)+3W_2(L)+3(L-\lfloor L\rfloor) &&(L\ge0),\\
D_3(k+1)&\le D_3(k)+3D_2(k)+3 &&(k\ge1).
\end{aligned}
```

Summing the first inequality gives the earlier $W_3(L)=O(L^{8/5})$ bound from the planar waste exponent $3/5$. The direct construction above improves $8/5$ to $3/2$. Summing the second gives $c_3^{\ast}(k)=O(k^{11/8})$ using Ryu’s planar exponent $3/8$, or $O(k^{7/5})$ using the Lean-checked planar exponent $2/5$. Both improve the exponent in Karimi’s $O(k^{3/2})$ construction. [Bui](https://arxiv.org/abs/2508.04603v2) · [McClenagan](https://arxiv.org/abs/2602.01484) · [Ryu](https://doi.org/10.5281/zenodo.23278927) · [Karimi](https://www.preprints.org/manuscript/202611.0598)

### Lean verification of the cubic asymptotics

| Result | What Lean verifies |
| --- | --- |
| $W_3(L)=O(L^{3/2})$ | Unconditional for real $L\ge1$. The explicit constant $65\,536\,000\,000$ is unoptimized. For $k\ge1$ the same bound in terms of $k$ holds uniformly for $L=k+r$ with $0\le r\le1$. [Pointwise bound](../SquarePacking/CubePacking/CubicWaste.lean#L82) · [Asymptotic bound](../SquarePacking/CubePacking/CubicWaste.lean#L87) · [Uniform estimate](../SquarePacking/CubePacking/CubicWaste.lean#L97) · [Half-integers](../SquarePacking/CubePacking/CubicWaste.lean#L104) |
| $W_3(k+r)=\Theta_r(k^{3/2})$ | For fixed $0<r<1$, the lower direction assumes the distance-to-integers lower bound or the boundary phase estimate. [From the lower bound](../SquarePacking/CubePacking/CubicWaste.lean#L114) · [From phase balance](../SquarePacking/CubePacking/CubicWaste.lean#L151) · [Half-integers](../SquarePacking/CubePacking/CubicWaste.lean#L158) |
| The shell inequalities for $M_3$, $W_3$, and $D_3$ | An explicit packing by rotated slabs, edge rows, and a corner cube proves the finite recurrences. [Construction and count](../SquarePacking/CubePacking/Asymptotics/Shell.lean#L169) |
| Upper exponents from shells | A planar upper exponent $a\ge0$ gives cubic exponent $1+a$ for waste and for the strict deletion count. The port of Daniel’s staircase proof supplies the planar $2/5$ input, so $c_3^{\ast}(k)=O(k^{7/5})$ is unconditional here. The $11/8$ deficiency bound still needs the planar $3/8$ upper estimate. [Verified cubic $7/5$ bound](../SquarePacking/CubePacking/Asymptotics/Staircase.lean#L73) · [Waste](../SquarePacking/CubePacking/Asymptotics/ShellBounds.lean#L44) · [Deficiency](../SquarePacking/CubePacking/Asymptotics/ShellBounds.lean#L94) |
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

For $c_3^{\ast}(k)/c_2^{\ast}(k)\to\infty$, the missing step is a uniform bound $Cw$ at multiple-face junctions. Lean fixes a smooth kernel of mass one supported on $[-2,2]^3$ and a surrounding window of radius six in the maximum norm. Compactness gives a threshold $\delta(\varepsilon)$ for this kernel at every window location. The ratio argument needs $\delta(\varepsilon)$ proportional to $\varepsilon$. This is where the single-frame mixed-slice estimate and the two-frame junction argument in Section 3 enter. The $3/2$ lower bound for wasted volume needs control of transported phases. The $13/12$ and locally axial $7/6$ deletion bounds need the compensated-integrability and energy estimates that bound the chord contributions in Sections 6–8. [Uniform small-waste estimate for this kernel](../SquarePacking/CubePacking/Asymptotics/WindowCriterion.lean#L57) · [Ratio from the linear estimate in the same window](../SquarePacking/CubePacking/Asymptotics/WindowCriterion.lean#L66)

A further draft uses local conservation to propose $W_3(L)\gtrsim k^{11/10}$ for every $k-1/2\le L<k$, and hence $c_3^{\ast}(k)\gtrsim k^{11/10}$. Its small-angle and compensated-integrability estimates still need Lean proofs. A separate construction uses Ryu’s geometric lemmas to propose leading constants below $25.75$ for $D_2(k)/k^{3/8}$ and $38.62$ for $D_3(k)/k^{11/8}$ in the limit superior. Those constants also remain to be verified.

## Packing hypercubes in arbitrary dimension

```math
s_d(k^d-1)=k \qquad(d,k\ge2).
```

Removing one tile from the regular grid gives the upper bound. For the lower bound, a strip measure counts tile volume between two parallel hyperplanes and gives half weight to the sections on those planes. When $k\ge3$ the resulting count allows at most $k^d-2$ tiles in a strictly smaller box. When $k=2$ a single middle section suffices. [Strip estimates](../SquarePacking/HypercubePacking/OneDeletion.lean#L75) · [Middle-section estimate](../SquarePacking/HypercubePacking/MiddleSection.lean#L126)

The transfer to higher dimensions uses a two-dimensional slice near a square face of the container. Nearly aligned tiles supply unit squares in that slice. The proof bounds the excess section area using the uncovered volume near the walls. This compares $W_d(x)=x^d-M_d(x)$ with $W_2(x)$, where $M_d(x)$ is the maximum number of tiles that fit at side $x$. As $x$ approaches $k$ from below, the wasted volume tends to the first deletion count that permits a smaller side. [Local estimates on the slice](../SquarePacking/HypercubePacking/DimensionTransfer.lean#L19) · [From local estimates to waste](../SquarePacking/HypercubePacking/FaceTransfer.lean#L176)

| Theorem | Lean declaration |
| --- | --- |
| $\inf_{d\ge1}s_d(2)\ge 38/25=1.52$. Exactly one unit cube fits at every side $1\le L\le 38/25$. | [Uniform lower bound](../SquarePacking/HypercubePacking/CommonBall.lean#L177) · [Each dimension](../SquarePacking/HypercubePacking/CommonBall.lean#L171) · [Exact packing number](../SquarePacking/HypercubePacking/CommonBall.lean#L157) |
| At those sides every unit cube contains the closed Euclidean ball of radius $1-L/2$ about the container centre. This is the largest radius guaranteed for all placements. | [Common ball](../SquarePacking/HypercubePacking/CommonBall.lean#L93) · [Sharp radius](../SquarePacking/HypercubePacking/CommonBall.lean#L119) |
| $s_d(k^d-1)=k$ for integers $d,k\ge2$. At side two, $c_d^{\ast}(2)\ge 2^d-\lceil(1+\sqrt2)2^{d-2}\rceil$. | [minimumSide_pow_sub_one](../SquarePacking/HypercubePacking/OneDeletion.lean#L100) · [cStar_two_lower](../SquarePacking/HypercubePacking/MiddleSection.lean#L179) |
| For each $d\ge2$ there is a $C_d>0$ such that $W_d(x)\ge C_dW_2(x)$ for every real $x\ge1$. One may take $C_2=1$ and $C_3=1/3$. | [minimumWaste_transfer](../SquarePacking/HypercubePacking.lean#L116) · [Planar identity](../SquarePacking/HypercubePacking/Plane.lean#L138) · [Cubic coefficient](../SquarePacking/HypercubePacking.lean#L53) |
| For each $d\ge2$ there is an $a_d>0$ such that $c_d^{\ast}(k)\ge1+\lfloor a_dc_2^{\ast}(k)\rfloor$ for every $k\ge2$. One may take $a_d=C_d/2$, and $a_3=2/3$ works in this finite bound. | [cStar_transfer](../SquarePacking/HypercubePacking.lean#L139) · [Choice of coefficient](../SquarePacking/HypercubePacking.lean#L76) · [Dimension three](../SquarePacking/HypercubePacking.lean#L45) |
| $\lim_{x\uparrow k}W_d(x)=c_d^{\ast}(k)+1$ for all integers $d,k\ge1$. | [tendsto_minimumWaste_left_cStar](../SquarePacking/HypercubePacking/Deficiency.lean#L141) |

For each fixed $d\ge2$, the new planar estimate also gives $W_d(k-\delta)\ge c_d k^{3/8}$ for all sufficiently large $k$ and every $0<\delta\le1/2$. [Uniform bound below an integer](../SquarePacking/HypercubePacking.lean#L199)

In each fixed dimension $d\ge2$ these comparisons give $W_d(k+\tfrac12)=\Omega_d(k^{3/5})$ and $c_d^{\ast}(k)=\Omega_d(k^{3/8})$. In particular, removing any fixed number of tiles still requires side $k$ for all sufficiently large $k$. [Half-integer bound](../SquarePacking/HypercubePacking.lean#L147) · [Deletion growth](../SquarePacking/HypercubePacking.lean#L176) · [Fixed deletions](../SquarePacking/HypercubePacking.lean#L186)

### A common ball in every dimension

At side $1.52$, every unit hypercube covers the same ball of radius $0.24$. Two tiles would overlap in their interiors. To see why the radius is sharp, place an axis-parallel unit cube in a corner. Its nearest face to the container centre is exactly $1-L/2$ away.

The proof uses [Hosono’s centre criterion](https://github.com/wand125/square-packing/tree/7c3e68ec3fa770afd5f46cc501802ea65af34321/problems/cubes-n-dim/spectral). Write $U$ for the orientation matrix of a tile and $w_i=\sum_j |U_{ij}|$ for its width along coordinate $i$. Each wall bounds the tile’s displacement from the container centre along that coordinate by $(L-w_i)/2$. The key estimate for each intrinsic axis $j$ is

```math
\sum_i |U_{ij}|(L-w_i)\le L-1.
```

To prove it, reflect rows to make column $j$ nonnegative. When two opposite-sign entries in another column have absolute values summing to more than $25/19$, orthogonality forces a large same-sign pair in a second column. The saving in that column covers the excess in the first. Distinct exceptional columns use distinct compensating columns, so the estimates can be summed. [Row estimates](../SquarePacking/HypercubePacking/CommonBall/Rows.lean#L123) · [Compensating column](../SquarePacking/HypercubePacking/CommonBall/Companion.lean#L177) · [Summation](../SquarePacking/HypercubePacking/CommonBall/Columns.lean#L224) · [Width inequality](../SquarePacking/HypercubePacking/CommonBall/Columns.lean#L250)

### Growth as the dimension increases

Fix an integer $k\ge2$ and let $A_d(k)$ be the largest number of unit $d$-cubes that fit at some side strictly below $k$. Products multiply the counts, so Fekete’s lemma gives a limit $\rho_k=\lim_{d\to\infty}A_d(k)^{1/d}$. Every individual dimension supplies a lower bound $A_d(k)^{1/d}\le\rho_k$. The same limit-existence result holds for optimal counts at every fixed real side $x\ge1$. [Product of rotated packings](../SquarePacking/HypercubePacking/Product.lean) · [Growth-rate theorems](../SquarePacking/HypercubePacking/DimensionLimit.lean#L90)

At side two, Lean also proves $\rho_2=1$ if and only if $s_d(2)=2$ in every positive dimension. The draft’s quantitative estimates $A_d(2)\le2^d e^{-d/500}$ and $A_d(k)\le k^d e^{-\eta_k\sqrt d}$ for fixed $k\ge2$ still require its simultaneous-section and concentration arguments. [Side-two characterization](../SquarePacking/HypercubePacking/DimensionLimit.lean#L104)

The dimension-transfer and deletion proofs appear in *From square packing to hypercube packing*. [Paper](../papers/from-square-packing-to-hypercube-packing.pdf) · [LaTeX source](../papers/from-square-packing-to-hypercube-packing.tex) · [Lean theorems](../SquarePacking/HypercubePacking.lean) · [Repository verification instructions](../README.md#verify-the-proofs)
