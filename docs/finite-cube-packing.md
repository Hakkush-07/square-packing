# Finite cube packings

[All results](../README.md#results) · [Notation](notation.md) · [Finite square packings](finite-square-packing.md) · [Unavoidable sets](unavoidable-sets.md) · [Cube transfers](cubic-asymptotics.md#packing-cubes-in-three-dimensions) · [Hypercubes](hypercube-packing.md) · [Verification](verification.md)

Let $s_3(n)$ be the least side of a cube containing $n$ unit cubes. Each tile can rotate independently. The interiors must be disjoint.

## What forces side three?

The proposed [computer-assisted proof for 16 cubes](#sixteen-cubes-and-the-common-face) shows that even after **eleven** cubes are removed from a $3\times3\times3$ grid, the remaining cubes still require side three.

```math
\boxed{s_3(n)=3\qquad(16\le n\le27).}
```

Any packing of more than 16 cubes contains a packing of 16, and the grid attains side three through 27. Equivalently, $c_3^{\ast}(3)\ge11$. The proof combines Lean with [external geometric checks](../verification/external/sixteen/README.md#reproducing-the-checks) to determine which marks can belong to the same tile. It leaves open whether 15 cubes fit below side three.

Two shorter proofs use different ways of counting. The [19-cube proof](#why-19-cubes-need-side-three) assigns weights to 42 points. Lean proves the count using an [external orientation check](../verification/external/side-three-covers/README.md). The [22-cube proof](#why-22-cubes-need-side-three) gives a symmetric set of 21 points that meets every possible tile. [Lean](../SquarePacking/CubePacking/TwentyTwo.lean#L15) verifies the entire 21-point argument.

## Results by count

| Number of cubes | Minimum side or lower bound | Argument and verification |
|---|---|---|
| $2\le n\le8$ | $s_3(n)=2$ | [Centre point](#small-counts-and-the-first-cube-beyond-a-grid) · [Lean](../SquarePacking/CubePacking/SmallCounts.lean#L28) |
| $9\le n\le10$ | $s_3(n)=2+1/\sqrt2$ | [Eight marks and two layers](#small-counts-and-the-first-cube-beyond-a-grid) · [Lean](../SquarePacking/CubePacking/SmallCounts.lean#L57) |
| $n=12$ | $s_3(12)\ge2.708$ | [Eleven marks](unavoidable-sets.md#where-to-place-the-eleven-marks) · [Lean](../SquarePacking/CubePacking/SmallCounts.lean#L67) |
| $16\le n\le27$ | $s_3(n)=3$ | [Adjacent edge midpoints and their common face](#sixteen-cubes-and-the-common-face) · Proposed proof using [Lean](../SquarePacking/CubePacking/Sixteen.lean#L49) and [external geometric checks](verification.md#side-three) |
| $n=m^3+1$, $m\ge1$ | $s_3(n)\ge2+(m-1)/\sqrt2$ | [Grid of marks](#small-counts-and-the-first-cube-beyond-a-grid) · [Lean](../SquarePacking/CubePacking/SmallCounts.lean#L23) |
| $58\le n\le64$ | $s_3(n)=4$ | [Weighted planes](#weighted-parallel-planes) · [Lean + computation](verification.md#weighted-planes) |
| $n=113$ | $s_3(113)>4.97607$ | [Square-containing sections](#twenty-squares-from-114-cubes) · [Lean](../SquarePacking/CubePacking/SquareSections.lean#L116) + [computation](verification.md#square-containing-sections) with [de Winter’s $s(20)=5$](https://github.com/jlevy/squares/issues/1227) |
| $114\le n\le125$ | $s_3(n)=5$ | [Square-containing sections](#twenty-squares-from-114-cubes) · [Lean](../SquarePacking/CubePacking/SquareSections.lean#L76) + [computation](verification.md#square-containing-sections) with [de Winter’s $s(20)=5$](https://github.com/jlevy/squares/issues/1227). [Planar area](../SquarePacking/CubePacking/SquareSections.lean#L65) suffices from 117. |
| $209\le n\le216$ | $s_3(n)=6$ | [Weighted planes](#weighted-parallel-planes) · [Lean + computation](verification.md#weighted-planes) |
| $335\le n\le343$ | $s_3(n)=7$ | [Weighted planes](#weighted-parallel-planes) · [Lean + computation](verification.md#weighted-planes) |
| $504\le n\le512$ | $s_3(n)=8$ | [Weighted planes](#weighted-parallel-planes) · [Lean + computation](verification.md#weighted-planes) |
| $722\le n\le729$ | $s_3(n)=9$ | [Seven deletions](cubic-asymptotics.md#seven-deletions-from-a-cubic-grid) · [Lean interval](../SquarePacking/CubePacking/SevenDeletions.lean) |
| $k^3-9\le n\le k^3$, integers $10\le k\le12$ | $s_3(n)=k$ | [Nine deletions](cubic-asymptotics.md#nine-through-twelve-deletions-from-a-cubic-grid) · [Lean interval](../verification/Signatures.lean#L9124-L9129) |
| $k^3-10\le n\le k^3$, integers $13\le k\le16$ | $s_3(n)=k$ | [Ten deletions](cubic-asymptotics.md#nine-through-twelve-deletions-from-a-cubic-grid) · [Lean interval](../SquarePacking/CubePacking/TenDeletions.lean#L26) |
| $k^3-11\le n\le k^3$, integers $17\le k\le39$ | $s_3(n)=k$ | [Eleven deletions](cubic-asymptotics.md#nine-through-twelve-deletions-from-a-cubic-grid) · [Lean interval](../SquarePacking/CubePacking/ElevenDeletions.lean#L26) |
| $k^3-12\le n\le k^3$, integers $k\ge40$ | $s_3(n)=k$ | [Twelve deletions](cubic-asymptotics.md#nine-through-twelve-deletions-from-a-cubic-grid) · [Lean interval](../verification/Signatures.lean#L9131-L9138) |

Each guarantee in the last five rows continues at every larger grid size. The [Lean transfers](verification.md#finite-transfers-from-the-plane) use the same half-strip computation and [local or reported planar bounds](grid-deficiency.md#guarantees-for-larger-grids).

The [weighted-plane bounds](#weighted-parallel-planes) at sides 5–8 and the transfer from side nine give $s_3(k^3-7)=k$ for every $k\ge5$. With the reported planar inputs, the [half-strip bound](cubic-asymptotics.md#nine-through-twelve-deletions-from-a-cubic-grid) gives $s_3(991)=10$, $s_3(2187)=13$, $s_3(4902)=17$ and $s_3(63988)=40$ at the next four starting sides.

The thresholds above are the endpoints proved by these arguments. They need not be the first counts that force each side. The [planar transfer](cubic-asymptotics.md#what-the-transfer-gives-at-side-three) gives a different way to obtain exact sides from square packings. The [side-four point construction](unavoidable-sets.md#between-52-and-59-marks-at-side-four) is a separate working argument.

## Sixteen cubes and the common face

Suppose 16 cubes fit below side three. Moving their centres slightly farther apart gives disjoint closed tiles with room to translate the whole packing. Mark the twelve edge midpoints and six face centres of the concentric unit cube. The ownership argument forces all eighteen marks into tiles. Exactly eleven tiles own the twelve midpoints. One tile, $D$, owns the midpoints of two edges meeting at a vertex. The other ten own one midpoint each. [Midpoint ownership](../verification/external/sixteen/ownership.md)

Choose coordinates so the two edges lie on the positive $x$ face. Counting the contributions on its two neighboring faces forces $D$ to contain a face centre. Local width tests exclude the five alternatives to the centre of the common face. Convexity now puts an entire triangle in $D$. Its points are unavailable to every other tile. [Common-face argument](../verification/external/sixteen/common-face.md#which-face-centre-belongs-to-the-repeated-owner) · [Lean proof of triangle containment](../SquarePacking/CubePacking/Sixteen/Face.lean)

![The positive x face. The tile D contains the triangle with vertices at the face centre and the midpoints of the top and right edges. The other two edges point to vertex 1.](assets/sixteen-cubes-common-face.svg)

With these three marks fixed, the corner, edge and face assignments leave **194** incidence patterns up to exchanging the two remaining axes. In 172 patterns at least one of the ten single-midpoint owners also owns two face centres. The first local tests eliminate 140 of these patterns, leaving 32. In the other 22, each single-midpoint owner holds at most one face centre. For example, in four of the 32 surviving patterns, the geometry forces both $D$ and a different tile to contain the point $(0.52,0,-0.25)$ relative to the container centre. Their disjointness rules out all four. [Case index and geometric exclusions](../verification/external/sixteen/common-face.md#the-two-branches) · [Two checks for the shared point](../verification/external/sixteen/two/)

**Verification.** Lean proves the generic translation and mark budgets, reconstructs the [owner maps](../SquarePacking/CubePacking/Sixteen/Ownership.lean) and checks the 194 patterns in both views. It joins the quadratic arcs in board coordinates and derives contradictions from points and segments forced into different tiles. The [interval and deletion theorems](../SquarePacking/CubePacking/Sixteen.lean) take explicit geometric hypotheses. The [external checks](../verification/external/sixteen/README.md) cover the local inequalities, the labelled configurations, the point lists and the interval searches over rotations and translations.

## From unavoidable sets to packing bounds

A finite set of points is [unavoidable](unavoidable-sets.md#how-marks-bound-packings) if every unit cube in the container contains at least one of its points. Boundary hits count. If a packing fits in a strictly smaller box, we can expand the distances between its centres so that even the closed tiles are disjoint. Each mark can then belong to at most one tile.

More generally, give the marks nonnegative integer weights. If every unit tile at side $L$ receives weight at least $m>0$ and the total weight is $B$, then a packing of $n$ tiles below side $L$ satisfies $nm\le B$. This works in every dimension. [Finite piercing theorem](../SquarePacking/Piercing/Finite.lean#L66) · [Weighted theorem](../SquarePacking/Piercing/Finite.lean#L27)

**Why go beyond counting?** Dividing every weight by $m$ gives a fractional cover of mass $B/m$. At side three the [fractional piercing bound](unavoidable-sets.md#fractional-piercing-at-side-three) gives $B/m\ge52/3>17$. So the inequality $n\le B/m$ alone cannot rule out even 17 cubes. The [16-cube argument](#sixteen-cubes-and-the-common-face) also uses the positions of the marks to force a whole triangle into one tile.

## Why 19 cubes need side three

The 19-cube theorem follows from **42 marks** with total weight $54$. Every closed tile receives at least three units, so a packing below side three has at most $54/3=18$ tiles. The $3\times3\times3$ grid gives the matching upper bound, so $s_3(19)=3$. [Theorem](../SquarePacking/CubePacking/Nineteen.lean#L38)

The animation includes the centre of the container as a 43rd mark with weight two. Even with this extra mark, the available $56$ units fall short of the $57$ needed by 19 tiles. [Disjoint tiles](../SquarePacking/CubePacking/Geometry/Normalization.lean#L18) · [Weight per tile](../SquarePacking/CubePacking/Nineteen.lean#L22) · [Counting argument](../SquarePacking/CubePacking/Nineteen/Marks.lean#L56)

![Eight cubes disappear from a 3-by-3-by-3 grid. A transparent unit cube moves through the 43 marks, highlighting the ones it contains. The final count compares the 57 units of weight needed by 19 cubes with the 56 available.](assets/nineteen-cubes.gif)

For the 42-mark proof, measure coordinates from the container centre and take all sign choices and coordinate permutations of the following points.

| Mark | Representative | Number | Weight per mark |
| --- | --- | ---: | ---: |
| Face centre | $(1/2,0,0)$ | 6 | 1 |
| Shifted vertex | $(3/5,3/5,1/2)$ | 24 | 1 |
| Edge midpoint | $(1/2,1/2,0)$ | 12 | 2 |

These 42 marks have weight $54$. The gold points in the animation illustrate the two ways of collecting three units.

- **$2+1$.** A tile containing an edge midpoint also contains a mark of weight one, either a face centre or a shifted vertex. In the last orientation case, missing two shifted vertices forces the face centre into the tile. An [external checker](../verification/external/side-three-covers/README.md) replays a subdivision into 2,481 boxes using exact arithmetic. Lean proves [coverage from a successful replay](../SquarePacking/CubePacking/SideThree/Orientation/Certificate.lean), [validity of the bounds](../SquarePacking/CubePacking/SideThree/Orientation/Sound.lean#L129) and the [geometric implication](../SquarePacking/CubePacking/SideThree/Orientation/Cover.lean#L82).
- **$1+1+1$.** A tile missing all edge midpoints contains either three shifted vertices at one corner or a face centre on each axis. The central case uses four segments joining two face centres to two edge midpoints. The point three-eighths of the way along each segment lies in the inscribed ball under the assumed misses. This forces four distinct violated coordinate constraints in three dimensions. [Corner case](../SquarePacking/CubePacking/SideThree/Corner.lean#L75) · [Distance estimate](../SquarePacking/CubePacking/SideThree/Segment.lean#L31) · [Central case](../SquarePacking/CubePacking/SideThree/Central.lean#L97)

Given this orientation cover, Lean proves both [the 42-mark covering theorem](../SquarePacking/CubePacking/SideThree/Classification.lean#L98) and [the bound of 18 tiles below side three](../SquarePacking/CubePacking/Nineteen.lean#L27). The proof uses the [disk estimates](../SquarePacking/CubePacking/Geometry/DiskBounds.lean#L66), [rectangular section](../SquarePacking/CubePacking/Geometry/DiskBounds.lean#L219), [unit chord](../SquarePacking/CubePacking/Geometry/UnitChord.lean#L89) and [shifted chord](../SquarePacking/CubePacking/SideThree/Shifted.lean#L68).

## Why 22 cubes need side three

Start with the 27 points of $\lbrace 1,3/2,2\rbrace^3$ and remove the six face centres of the central unit cube $[1,2]^3$. Its eight vertices, twelve edge midpoints and centre remain. **Every closed unit cube inside $[0,3]^3$ contains at least one of these 21 points**, whatever its orientation.

![Five cubes disappear from a 3-by-3-by-3 grid, leaving 22. The central unit cube’s 21 marks appear. As a transparent unit cube moves and rotates, the marks inside it turn gold.](assets/twenty-two-cubes.gif)

This [21-point lemma](../SquarePacking/CubePacking/TwentyTwo/Cover.lean#L38) has two consequences.

- **Packing.** Below side three, the separated tiles need distinct marks. At most 21 cubes fit, and the grid holds 22 at side three. Thus [$s_3(22)=3$](../SquarePacking/CubePacking/TwentyTwo.lean#L21).
- **Piercing.** The same points meet every possible tile, giving [$\tau_3(3)\le21$](../SquarePacking/Piercing/SideThree.lean#L21). The [20-point construction](unavoidable-sets.md#twenty-marks-at-side-three) improves this bound with additional external checks. Requiring every hit to lie in the tile interior [raises the minimum to 27](unavoidable-sets.md#cubes-of-sides-three-and-four).

The geometric proof splits according to how many coordinates of a tile centre lie outside $[1,2]$. Near an edge, a half-unit chord reaches a marked height. Near a face, a disk and a four-point section lemma capture a vertex or an edge midpoint. Lean verifies these estimates for arbitrary orthogonal orientations. [Half-unit chord](../SquarePacking/CubePacking/Geometry/Sections.lean#L283) · [Four-point section](../SquarePacking/CubePacking/Geometry/FourPoints.lean#L142)

[Paper](../papers/twenty-two-unit-cubes-require-a-cube-of-side-three.pdf) · [LaTeX source](../papers/twenty-two-unit-cubes-require-a-cube-of-side-three.tex) · [Lean counting argument](../SquarePacking/CubePacking/TwentyTwo.lean#L15)

## Small counts and the first cube beyond a grid

The same [piercing argument](../SquarePacking/Piercing/Transfer.lean#L66) gives the exact sides through ten cubes.

```math
s_3(n)=
\begin{cases}
2 & 2\le n\le8,\\
2+1/\sqrt2 & 9\le n\le10.
\end{cases}
```

At side two every closed tile contains the centre. Thus only one tile fits below side two, and the ordinary grid holds eight at side two. This also gives $c_3^\ast(2)=6$. [Interval](../SquarePacking/CubePacking/SmallCounts.lean#L28) · [Deletion threshold](../SquarePacking/CubePacking/SmallCounts.lean#L46)

For nine and ten, [Friedman’s construction](https://erich-friedman.github.io/packing/cubincub/) uses two layers of five. Each layer has four corner squares and one central square turned through $45^\circ$. [Hosono proved optimality](https://github.com/wand125/square-packing/tree/main/problems/cubes-in-cube). The Lean proof here uses the [eight-point grid](unavoidable-sets.md#why-nine-and-ten-are-skipped) to rule out nine cubes at every smaller side. [Two layers](../SquarePacking/CubePacking/SmallCounts.lean#L50) · [Exact sides](../SquarePacking/CubePacking/SmallCounts.lean#L57)

More generally, $m^3$ marks suffice at side $2+(m-1)/\sqrt2$ for each integer $m\ge1$. Hence $s_3(m^3+1)\ge2+(m-1)/\sqrt2$. The [eleven-point construction](unavoidable-sets.md#where-to-place-the-eleven-marks) gives a further bound for twelve cubes.

| Lower bound | Lean proof |
| --- | --- |
| $s_3(12)\ge2.708$ | [Eleven marks](../SquarePacking/CubePacking/SmallCounts.lean#L67) |
| $s_3(28)\ge2+\sqrt2$ | [27 grid points](../SquarePacking/CubePacking/SmallCounts.lean#L70) |
| $s_3(65)\ge2+3/\sqrt2$ | [64 grid points](../SquarePacking/CubePacking/SmallCounts.lean#L75) |

## Twenty squares from 114 cubes

If 114 unit cubes fit at side $L<5$, one horizontal plane cuts at least **twenty** cubes in sections that each contain a full unit square. All twenty squares fit together in the original $L\times L$ footprint. A large section area alone would not imply this. For example, the central section perpendicular to a body diagonal is a regular hexagon of area $3\sqrt3/4>1$ that contains no unit square. [Paper](../papers/twenty-squares-from-114-cubes.pdf) · [LaTeX](../papers/twenty-squares-from-114-cubes.tex)

Give each sampled plane an area weight and fourteen of the planes an additional weight for a section containing a square. The two external programs check that a single cube in the height-five slab earns at least one unit. Translate the packing vertically to avoid vertices on the sampled planes. The sections at each height have disjoint interiors and total area at most $L^2$. If $m$ is the largest number of square-containing sections on any one of the fourteen planes, summing over the cubes gives

```math
n\le4.10624\,L^2+0.596\,m.
```

Substituting $L<5$ gives four thresholds for $m$.

| Cubes | Squares forced on one plane if $L<5$ | Consequence from the certificate |
| ---: | ---: | --- |
| 114 | 20 | $s_3(114)\ge s(20)$ |
| 115 | 21 | $s_3(115)\ge s(21)$ |
| 116 | 23 | $s_3(116)\ge s(23)$ |
| 117 | 25 | $s_3(n)=5$ for $117\le n\le125$ by planar area and the cubic grid |

**Exact side five.** [Joost de Winter's planar result $s(20)=5$](https://squaremath.org/cases/20.html) gives $m\le19$ when $L<5$. Hence $n<4.10624\cdot25+0.596\cdot19=113.980$. The cubic grid gives the matching upper bound, so **$s_3(n)=5$ for $114\le n\le125$** and $c_3^\ast(5)\ge11$. Keeping $L^2$ in the estimate gives

```math
s_3(113)\ge\sqrt{\frac{113-19\cdot0.596}{4.10624}}>4.97607.
```

The planar result is an external input. [Evan Daniel's $s(21)=5$](https://squaremath.org/cases/21.html) independently suffices for the range starting at 115. [De Winter's submission and review](https://github.com/jlevy/squares/issues/1227)

Lean derives the [one-cube inequality](../SquarePacking/CubePacking/SquareSections/LocalChecks.lean) from the phase and box checks, then proves the common-plane deduction and the implications above. The [external arithmetic](../verification/external/square-sections/arithmetic.py) checks the continuous estimates and rounding. Python and C++ replay the 201 phases and 210,793 boxes. [Lean theorems](../SquarePacking/CubePacking/SquareSections.lean) · [Certificate and replay commands](../verification/external/square-sections/README.md)

For 118 through 125 cubes, the [weighted-plane proof](#weighted-parallel-planes) needs only section areas. It avoids both the test for a unit square inside a section and the cited planar packing bounds.

## Weighted parallel planes

**Computer-assisted result.** The intervals below use a Lean reduction and an external finite computation. At side four, for example, the budget is strictly less than 58. A packing of 58 cubes therefore cannot fit below side four, and a grid supplies the upper bound for every count through 64. The calculation leaves the case of 57 cubes undecided.

| Side $k$ | Exact budget | Counts with $s_3(n)=k$ | Lower bound on $c_3^{\ast}(k)$ |
| --- | ---: | --- | ---: |
| 4 | 57.9392 | $58\le n\le64$ | 6 |
| 5 | 117.8950 | $118\le n\le125$ | 7 |
| 6 | 208.9152 | $209\le n\le216$ | 7 |
| 7 | 334.9052 | $335\le n\le343$ | 8 |
| 8 | 503.9104 | $504\le n\le512$ | 8 |

Cut the slab by horizontal planes at heights $z$ with weights $w_z$. A unit cube $Q$ contributes the area $A_Q(z)$ of its section at each plane. The weights are chosen so that $\sum_z w_z A_Q(z)\ge1$ for every cube. After strict separation, all sections in any one plane have total area at most $k^2$. Thus the number of tiles is at most $k^2\sum_z w_z$. [Counting argument](../SquarePacking/CubePacking/GridCover/WeightedSections.lean) · [Weight tables](../SquarePacking/CubePacking/GridCover/Planes.lean#L17)

**Lean.** The proof checks all five budgets and handles [nearly level cubes](../SquarePacking/CubePacking/GridCover/Phases.lean#L213) directly. For larger inclinations, it proves that the [initial box](../SquarePacking/CubePacking/GridCover.lean#L132) contains every relevant orientation and height after reflection. It then proves that the [rational tests and binary splits](../SquarePacking/CubePacking/GridCover.lean#L109) suffice. Both conclusions take the explicit hypothesis `Covered k (initialBox k)`. [Minimum side](../SquarePacking/CubePacking/GridCover.lean#L153) · [Deletion threshold](../SquarePacking/CubePacking/GridCover.lean#L162)

**External check.** The C++ program traverses the five subdivisions, with 4,420,155 terminal boxes in total. The program uses integer bounds with outward rounding. CI also compares its input with the weights and endpoints exported from Lean. The full subdivision trees are checked outside the Lean kernel. [Reproduction instructions and arithmetic](../verification/external/weighted-planes/README.md) · [Source](../verification/external/weighted-planes/slabs.cpp) · [Expected output](../verification/external/weighted-planes/expected.txt)

```sh
bash verification/external/weighted-planes/verify.sh
```
