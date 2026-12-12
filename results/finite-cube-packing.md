# Finite cube packings

[All results](../README.md#results) · [Unavoidable sets](unavoidable-sets.md) · [Cube transfers](cubic-asymptotics.md#packing-cubes-in-three-dimensions) · [Hypercubes](hypercube-packing.md) · [Verification](../docs/verification.md)

Let $s_3(n)$ be the least side of a cube containing $n$ unit cubes. Each tile can rotate independently. The interiors must be disjoint.

## What forces side three?

Even after **ten** cubes are removed from a $3\times3\times3$ grid, the remaining cubes cannot be repacked into a smaller container.

```math
\boxed{s_3(n)=3\qquad(17\le n\le27).}
```

The computer-assisted proof rules out 17 cubes below side three. Taking a subset gives the lower bound for every larger count, and a grid gives the upper bound through 27. Equivalently, $c_3^{\ast}(3)\ge10$, where $c_3^{\ast}(k)+1$ is the first number of deletions permitting strict compression. This leaves the case of 16 cubes open in this argument.

[Proof for 17 cubes](#seventeen-cubes-and-the-42-marks) · [Geometric checks](../verification/external/side-three/README.md) · [Scope of the Lean proof](#scope-of-verification)

## Results by count

| Number of cubes | Minimum side or lower bound | Argument |
|---|---|---|
| $2\le n\le8$ | $s_3(n)=2$ | [Centre point](#small-counts-and-the-first-cube-beyond-a-grid) |
| $9\le n\le10$ | $s_3(n)=2+1/\sqrt2$ | [Eight marks and two layers](#small-counts-and-the-first-cube-beyond-a-grid) |
| $n=12$ | $s_3(12)\ge2.708$ | [Eleven marks](unavoidable-sets.md#where-to-place-the-eleven-marks) |
| $17\le n\le27$ | $s_3(n)=3$ | [Weighted marks and local geometry](#seventeen-cubes-and-the-42-marks), computer-assisted |
| $n=m^3+1$, $m\ge1$ | $s_3(n)\ge2+(m-1)/\sqrt2$ | [Grid of marks](#small-counts-and-the-first-cube-beyond-a-grid) |
| $58\le n\le64$ | $s_3(n)=4$ | [Weighted planes](#weighted-parallel-planes), computer-assisted |
| $118\le n\le125$ | $s_3(n)=5$ | [Weighted planes](#weighted-parallel-planes), computer-assisted |
| $209\le n\le216$ | $s_3(n)=6$ | [Weighted planes](#weighted-parallel-planes), computer-assisted |
| $335\le n\le343$ | $s_3(n)=7$ | [Weighted planes](#weighted-parallel-planes), computer-assisted |
| $504\le n\le512$ | $s_3(n)=8$ | [Weighted planes](#weighted-parallel-planes), computer-assisted |

The thresholds above are the endpoints proved by these arguments. They need not be the first counts that force each side. The [planar transfer](cubic-asymptotics.md#what-the-transfer-gives-at-side-three) gives a different way to obtain exact sides from square packings. The [side-four point construction](unavoidable-sets.md#between-52-and-59-marks-at-side-four) is a separate working argument.

## Seventeen cubes and the 42 marks

Suppose 17 tiles fit in a box of side $x<3$. Dilate their centres by $3/x$ about a corner of the box while keeping the tiles at unit size. The resulting closed tiles are disjoint, since each is strictly inside its dilated copy. We can now count points that lie even on a tile boundary. [Separation](../SquarePacking/CubePacking/Geometry/Normalization.lean)

Mark the six face centres and twelve edge midpoints of the central unit cube. Add three points near each vertex by shifting two coordinates outwards by $1/10$. Each midpoint has weight two. Each of the other 30 marks has weight one and is called a *light mark*. Every tile contains marks of weight at least three, as shown in the [weighted argument for 19 cubes](#why-19-cubes-need-side-three).

Only three units of the total weight $54$ are left over after $17\cdot3=51$. We use this narrow margin to track which tile owns each midpoint.

Let $m$ count the tiles missing every edge midpoint. Each of these uses at least three light marks. Each of the other tiles needs a light mark and an edge midpoint. There are only 30 light marks and 12 midpoints, so

```math
17+2m\le30,\qquad 17-m\le12,\qquad m\in\{5,6\}.
```

For $m=6$, the other eleven tiles can use at most one extra light mark between them. We first count the edges they can occupy, then use a geometric test on opposite edges of a face. See [the six-tile case](#six-tiles-missing-every-midpoint).

For $m=5$, the other twelve tiles each contain a different edge midpoint. The proof follows points one fifth of a unit from each midpoint. A local test on one face forces some of these points into neighboring tiles. Propagating these implications eliminates the remaining assignments. See [the five-tile case](#five-tiles-missing-every-midpoint) and the [propagation rules](../verification/external/side-three/propagation.md). [Count](../SquarePacking/CubePacking/Seventeen/Count.lean#L76) · [Twelve owners](../SquarePacking/CubePacking/Seventeen/Accounting.lean#L114)

## From unavoidable sets to packing bounds

At side three, the arguments below give $\tau_3(3)\le21$ with ordinary marks and $\tau_3^{\ast}(3)\le18$ with fractional weights. Requiring interior hits costs exactly 27 marks. [The three piercing conventions](unavoidable-sets.md#how-marks-bound-packings)

A finite set of points is *unavoidable* if every unit cube in the container contains at least one of its points. Boundary hits count. If a packing fits in a strictly smaller box, we can expand the distances between its centres so that even the closed tiles are disjoint. Each mark can then belong to at most one tile.

More generally, give the marks nonnegative integer weights. If every unit tile at side $L$ receives weight at least $m$ and the total weight is $B$, then a packing of $n$ tiles below side $L$ satisfies $nm\le B$. This argument works in every dimension. The 22-cube proof uses unit weights. The 19-cube proof uses two weights. [Finite piercing theorem](../SquarePacking/Piercing/Finite.lean#L66) · [Weighted theorem](../SquarePacking/Piercing/Finite.lean#L27)

## Why 19 cubes need side three

The 19-cube theorem follows from **42 marks** with total weight $54$. Every closed tile receives at least three units, so a packing below side three has at most $54/3=18$ tiles. This proves $s_3(19)=3$ directly, without following the motions or assignments used for 17 cubes. [Theorem](../SquarePacking/CubePacking/Nineteen.lean#L38)

The animation includes the centre of the container as a 43rd mark with weight two. Even with this extra mark, the available $56$ units fall short of the $57$ needed by 19 tiles. [Disjoint tiles](../SquarePacking/CubePacking/Geometry/Normalization.lean#L18) · [Weight per tile](../SquarePacking/CubePacking/Nineteen.lean#L22) · [Counting argument](../SquarePacking/CubePacking/Nineteen/Marks.lean#L56)

![Eight cubes disappear from a 3-by-3-by-3 grid. A transparent unit cube moves through the 43 marks, highlighting the ones it contains. The final count compares the 57 units of weight needed by 19 cubes with the 56 available.](../docs/assets/nineteen-cubes.gif)

For the 42-mark proof, measure coordinates from the container centre and take all sign choices and coordinate permutations of the following points.

| Mark | Representative | Number | Weight per mark |
| --- | --- | ---: | ---: |
| Face centre | $(1/2,0,0)$ | 6 | 1 |
| Shifted vertex | $(3/5,3/5,1/2)$ | 24 | 1 |
| Edge midpoint | $(1/2,1/2,0)$ | 12 | 2 |

These 42 marks have weight $54$. The gold points in the animation illustrate the two ways of collecting three units.

- **$2+1$.** A tile containing an edge midpoint also contains a light mark, either a face centre or a shifted vertex. In the last orientation case, missing two shifted vertices forces the face centre into the tile. An [external checker](../verification/external/side-three-covers/README.md) replays a subdivision into 2,481 boxes using exact arithmetic. The [generator](../verification/generators/seventeen/seventeen_orientation.py) proposes the cuts. Lean proves [coverage from a successful replay](../SquarePacking/CubePacking/SideThree/Orientation/Certificate.lean), [validity of the bounds](../SquarePacking/CubePacking/SideThree/Orientation/Sound.lean#L129) and the [geometric implication](../SquarePacking/CubePacking/SideThree/Orientation/Cover.lean#L82).
- **$1+1+1$.** A tile missing all edge midpoints contains either three shifted vertices at one corner or a face centre on each axis. The central case uses four segments joining two face centres to two edge midpoints. The point three-eighths of the way along each segment lies in the inscribed ball under the assumed misses. This forces four distinct violated coordinate constraints in three dimensions. [Corner case](../SquarePacking/CubePacking/SideThree/Corner.lean#L75) · [Distance estimate](../SquarePacking/CubePacking/SideThree/Segment.lean#L31) · [Central case](../SquarePacking/CubePacking/SideThree/Central.lean#L97)

Given this orientation cover, Lean proves both [the 42-mark covering theorem](../SquarePacking/CubePacking/SideThree/Classification.lean#L98) and [the bound of 18 tiles below side three](../SquarePacking/CubePacking/Nineteen.lean#L27). The proof uses the [disk estimates](../SquarePacking/CubePacking/Geometry/DiskBounds.lean#L66), [rectangular section](../SquarePacking/CubePacking/Geometry/DiskBounds.lean#L181), [unit chord](../SquarePacking/CubePacking/Geometry/UnitChord.lean#L89) and [shifted chord](../SquarePacking/CubePacking/SideThree/Shifted.lean#L68).

## The corner patch

A tile that misses every edge midpoint and has a centre coordinate of absolute value at least $1/2$ occupies a corner. Reflect the centre into the positive octant. Lean proves that the tile contains the following square and its two coordinate permutations.

```math
[1/2,31/40]^2\times\{1/2\}.
```

The [corner-patch theorem](../SquarePacking/CubePacking/SideThree/Patch.lean#L19) follows by convexity from seven vertices. A [chord estimate](../SquarePacking/CubePacking/Geometry/Sections.lean#L228) with length $2(\sqrt2-1)$ handles the three vertices adjacent to the shared corner. The opposite vertices require two additional arguments.

- With two small centre coordinates, missing the vertex and both nearby edge midpoints would violate three distinct facet constraints. A weighted sum rules this out. The checker tests [6,962 regions](../verification/external/side-three-covers/triangle.txt). Lean proves the [passage from the weights to the geometric conclusion](../SquarePacking/CubePacking/SideThree/Patch/Triangle.lean#L29).
- With one small coordinate, the segment from a midpoint to the opposite vertex is oblique. Eliminating the longitudinal coordinate gives [two inequalities for the direction cosines](../SquarePacking/CubePacking/SideThree/Patch/Oblique/Scalar.lean). The [oblique checker](../verification/external/oblique/README.md) tests the polynomial identities and Bernstein coefficients. Lean proves [why the resulting estimates suffice](../SquarePacking/CubePacking/SideThree/Patch/Oblique/Tree.lean).

The [triangle generator](../verification/generators/seventeen/seventeen_triangle.py) and [oblique generator](../verification/generators/seventeen/seventeen_oblique.py) propose the certificates. The verification programs use the committed inputs, so regeneration is optional.

## Six tiles missing every midpoint

Suppose $m=6$. Among the six tiles, $a\in\{0,1\}$ are central and the others occupy distinct corners. Each central tile takes at least three face centres. This leaves $b=2+a$ corners unoccupied by the six tiles. Call these corners *available*.

Of the eleven tiles meeting a midpoint, at least $11-(6-3a)=5+3a$ miss all face centres. Each has at most two light marks. The [incident-pair lemma](../SquarePacking/CubePacking/SideThree/Representatives.lean#L39) pairs one of its shifted marks with a midpoint it contains. This assigns each such tile a distinct edge pointing to an available corner.

Let $j$ count the edges joining two available corners, and $i$ the available corners with no available neighbor. The $b$ corners have $3b-j$ incident edges in all. At each isolated corner the [moving-point argument](#moving-points-at-a-corner) rules out using all three. Each nonisolated corner meets at least one of the $j$ edges, so

```math
5+3a\le3b-j-i,\qquad 2j+i\ge b.
```

If $a=1$, then $b=3$ and $j+i\ge2$. At most seven edges can be assigned, but eight are needed. If $a=0$, two available corners remain. They must be adjacent, since two isolated corners allow only four assignments. The five edges incident with this adjacent pair are all assigned. Each of the six other midpoint owners takes exactly one of the six face centres.

The adjacent corners lie on two common faces. For each face, take the tile owning its centre and the two assigned tiles at the opposite edges through the two corners. These triples of tiles are disjoint. Only one extra light mark is available, so at least one triple has no extra mark. The [opposite-edge test](#opposite-edges-of-a-face) makes that triple impossible.

### Moving points at a corner

If all three edges at an isolated available corner were assigned there, three edge tiles would take its three shifted marks. The opposite ends of the edges are all occupied by [corner patches](#the-corner-patch). Each tile either contains both its initial probes or satisfies a moving-point condition. In either event it contains at least one of the three initial probes. Since the tiles are disjoint, each takes exactly one, ruling out the first alternative. Follow three paths in each of the two cyclic orders around the corner. The [motion lemma](../SquarePacking/CubePacking/SideThree/Motion.lean#L57) forces each tile to meet at least one of two paths at every time. Disjointness makes the assignment unique, and connectedness keeps it fixed. The two orders impose [incompatible assignments](../SquarePacking/CubePacking/SideThree/Motion.lean#L118).

Lean also proves that the [two paths in edge coordinates](../SquarePacking/CubePacking/SideThree/LocalFrame.lean#L139) suffice. The [moving-point argument](../verification/external/side-three/motion.md) treats tilted cubes by an interval search and nearly horizontal ones by direct estimates. The two ranges meet when the second-largest absolute vertical component is $1/20$.

For the split-corner test, write $x\ge y\ge z\ge0$ for the sorted absolute centre coordinates relative to the container centre. The direction of the assigned edge has coordinate $z$. If the smaller transverse coordinate is below $0.4$, the two disk estimates restrict the remaining test to

```math
x>0.5,\qquad 0.34<y<0.4,\qquad 0\le z<0.194.
```

The reduction uses the absence of the other two assigned shifts and the exclusion of the patch at the opposite end of the edge. [Disk inequalities](../SquarePacking/CubePacking/SideThree/Split.lean#L169) · [Centre bounds](../SquarePacking/CubePacking/SideThree/Split.lean#L202)

Lean proves the [split-corner test](../SquarePacking/CubePacking/SideThree/Transverse.lean#L150) throughout this range. Both probes belong to the tile at every distance from $0$ to $2/25$. If a probe is missed, so is the point one unit below it, which lies in the opposite patch. The two misses contradict a [vertical chord estimate](../SquarePacking/CubePacking/SideThree/Transverse/Chord.lean#L104). To prove that estimate, the [search program](../verification/generators/seventeen/seventeen_transverse.py) proposes nonnegative weights for the wall and missed-point inequalities. The external checker verifies [191 regions across 12 cases](../verification/external/side-three-covers/transverse.txt) with integer arithmetic. Lean proves [why the inequalities hold throughout each region](../SquarePacking/CubePacking/SideThree/Transverse/Sound.lean).

### Opposite edges of a face

Suppose a tile contains a face centre as its only light mark. Choose two opposite edges of that face. If the tile misses both midpoints, Lean proves that it meets a short segment on one of those edges or a parallel segment displaced outwards by $1/10$. With the face centre at $(1/2,0,0)$, the four possible segments are

```math
\{(1/2,t,\pm1/2):|t|\le 7/40\},\qquad
\{(3/5,t,\pm1/2):|t|\le 93/500\}.
```

The [face test](../SquarePacking/CubePacking/Seventeen/FaceTest.lean#L23) uses a [377-node subdivision](../SquarePacking/CubePacking/Seventeen/FaceTest/Inner.lean#L44) near the container centre. The key case farther out compares two vertical lines separated by $207/500$. If the tile misses both shifted marks on one line, the unit chord test on the other line forces a hit at height $1/2$ or $-1/2$. The checker verifies [576 regions](../verification/external/side-three-covers/face.txt) in 13 branches. Lean proves the [chord implication](../SquarePacking/CubePacking/Seventeen/FaceTest/Paired.lean#L46). The [certificate generator](../verification/generators/seventeen/seventeen_face.py) is optional.

Conversely, a tile assigned to an edge by its only light mark, a shifted vertex, [covers both segments](../SquarePacking/CubePacking/Seventeen/EdgeSegments.lean#L68) at that edge. This proof combines the corner chord estimates with [101 externally checked regions](../verification/external/side-three-covers/segments.txt) across four branches proposed by a [second generator](../verification/generators/seventeen/seventeen_segments.py). Disjointness therefore [rules out the two opposite edge assignments](../SquarePacking/CubePacking/Seventeen/Six.lean#L64). Together with the finite checks, the moving-point lemma gives the [reduction to five tiles missing the midpoints](../SquarePacking/CubePacking/Seventeen/Six.lean#L125).

## Five tiles missing every midpoint

Most midpoint owners can be assigned either to an endpoint of the edge or to an incident face. A midpoint owner containing all three shifted marks at one endpoint of its edge already spends two of the three spare units, so at most one tile can do this. The [assignment argument](../verification/external/side-three/assignment.md) also accounts separately for tiles containing multiple face centres. For the remaining owners the local tests give corner or face assignments. These restrict which points can be occupied on neighboring edges.

If a tile has only two light marks and both are face centres, [one of those faces contains its unique midpoint](../SquarePacking/CubePacking/Seventeen/Roles.lean#L45). If it has no shifted mark and at most one face centre, Lean proves the [face assignment](../SquarePacking/CubePacking/Seventeen/Roles.lean#L62) using the same face test.

One part of the assignment proof is the [middle vertex lemma](../SquarePacking/CubePacking/Seventeen/EdgeSegments/Wing.lean#L60). In the [no-face case](../verification/external/side-three/assignment.md#no-face-centre), a tile that misses a particular shifted mark must contain the point one fifth of a unit from the midpoint on its edge. A rotation handles one sign of the offset. For the other sign, two chord bounds and convexity force the point. The [segment proof](../SquarePacking/CubePacking/Seventeen/EdgeSegments/Large.lean#L52) uses the same lemma.

Lean also proves the [corner extension](../SquarePacking/CubePacking/Seventeen/Extend.lean#L42) used in the five-tile case. In the reflected coordinates above, if the corner tile misses $(1/5,1/2,1/2)$, it contains $(257/250,1/2,1/2)$. The [chord estimate](../SquarePacking/CubePacking/SideThree/Patch/Long.lean#L42) allows one transverse offset of up to $1/5$. Its length $207/250$ is exactly the distance between these two points. The oblique generator supplies 52 additional regions for this estimate.

## Scope of verification

The proof combines handwritten geometric reductions, finite interval searches, and Lean proofs. The [five subdivisions](../verification/external/side-three-covers/README.md) and the [oblique coefficients](../verification/external/oblique/README.md) supply the finite inputs. The four groups below identify the additional geometric inputs to the [Lean theorem in local coordinates](../SquarePacking/CubePacking/Seventeen.lean#L51). In particular, the motion and cross-edge arguments handle nearly horizontal tiles by a separate analytic estimate.

| Input | What the tile must do | Argument and programs |
| --- | --- | --- |
| [Motion](../SquarePacking/CubePacking/SideThree/LocalFrame.lean#L139) | Contain at least one of the two moving points at every time. | [Motion](../verification/external/side-three/motion.md) |
| [Cross](../SquarePacking/CubePacking/Seventeen/Cross.lean#L44) | Contain a point beyond the near corner if the extended opposite patch is missed. | [Cross-edge](../verification/external/side-three/cross.md) |
| [RoleGeometry.assign](../SquarePacking/CubePacking/Seventeen/Roles.lean#L17) | Admit a corner or face assignment when a shifted mark is present and the exceptional cases have been excluded. | [Assignment](../verification/external/side-three/assignment.md) |
| [Propagation](../SquarePacking/CubePacking/Seventeen/Relay.lean#L60) | Transfer ownership of the fifth points in `four`, `near` and `far`, and exclude two configurations with a second face centre in `eff`. | [Propagation](../verification/external/side-three/propagation.md) |

The [external checks](../verification/external/side-three/README.md) reproduce the finite searches. Lean proves the changes of coordinates for motion and cross-edge. The reductions to the searches, the analytic cases and the programs’ arithmetic are checked outside Lean.

Lean checks the [reduction by cube symmetries](../SquarePacking/CubePacking/Seventeen/Views.lean#L27) and proves that no assignment of edges to corners and faces satisfies all the rules. The [finite contradiction](../SquarePacking/CubePacking/Seventeen/Obstructions.lean#L26) uses 41,041 resolution steps checked by the Lean kernel. The [trace generator](../verification/generators/seventeen/seventeen.py) is optional.

Given the five finite covers, the oblique coefficient check, the [moving-point lemma](../SquarePacking/CubePacking/SideThree/Motion.lean#L57) and [six local geometric implications](../SquarePacking/CubePacking/Seventeen/Relay.lean#L78), Lean proves the [minimum side for 17](../SquarePacking/CubePacking/Seventeen.lean#L36), the [full interval](../SquarePacking/CubePacking/Seventeen.lean#L41) and the [deletion bound](../SquarePacking/CubePacking/Seventeen.lean#L46). The [independent proofs](../docs/verification.md#checking-a-side-three-result-on-its-own) need only the orientation check for 19 cubes and no external input for 22.

## Why 22 cubes need side three

Remove five cubes from a $3\times3\times3$ grid. The remaining 22 still need a container of side three, even when they can move and rotate independently.

![Five cubes disappear from a 3-by-3-by-3 grid, leaving 22. The central unit cube’s 21 marks appear. As a transparent unit cube moves and rotates, the marks inside it turn gold.](../docs/assets/twenty-two-cubes.gif)

Mark the eight vertices, twelve edge midpoints, and centre of the central unit cube $[1,2]^3$. Every closed unit cube inside $[0,3]^3$ contains at least one of these 21 points. For a packing in a strictly smaller container, move the tile centres apart by a common dilation. The closed tiles become disjoint and still lie inside the side-three box. Each tile then needs a different mark. This limits a strictly smaller container to 21 cubes, and the grid attains side three. [Paper](../papers/twenty-two-unit-cubes-require-a-cube-of-side-three.pdf) · [LaTeX source](../papers/twenty-two-unit-cubes-require-a-cube-of-side-three.tex) · [Lean counting argument](../SquarePacking/CubePacking/TwentyTwo.lean#L15)

The geometric proof splits according to how many coordinates of a tile centre lie outside $[1,2]$. Near an edge, a half-unit chord reaches a marked height. Near a face, a disk and a four-point section lemma capture a vertex or an edge midpoint. Lean verifies these estimates for arbitrary orthogonal orientations. [Half-unit chord](../SquarePacking/CubePacking/Geometry/Sections.lean#L283) · [Four-point section](../SquarePacking/CubePacking/Geometry/FourPoints.lean#L142)

[The 21-point lemma](../SquarePacking/CubePacking/TwentyTwo/Cover.lean#L38) · [The 22-cube theorem](../SquarePacking/CubePacking/TwentyTwo.lean#L21)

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
