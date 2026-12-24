# Seventeen cubes and the 42 marks

Seventeen unit cubes fit in the $3\times3\times3$ grid. For the lower bound, suppose they fit with disjoint interiors in a box of side $x<3$, with each tile free to rotate. Dilate their centres by $3/x$ about a corner of the box while keeping the tiles at unit size. The resulting closed tiles are disjoint, since each is strictly inside its dilated copy. We can now count points that lie even on a tile boundary. [Separation](../../../SquarePacking/CubePacking/Geometry/Normalization.lean)

Mark the six face centres and twelve edge midpoints of the central unit cube. Add three points near each vertex by shifting two coordinates outwards by $1/10$. Each midpoint has weight two. Each of the other 30 marks has weight one and is called a *light mark*. Every tile contains marks of weight at least three, as shown in the [weighted argument for 19 cubes](../../../results/finite-cube-packing.md#why-19-cubes-need-side-three).

Only three units of the total weight $54$ are left over after $17\cdot3=51$. We use this narrow margin to track which tile owns each midpoint.

Let $m$ count the tiles missing every edge midpoint. Each of these uses at least three light marks. Each of the other tiles needs a light mark and an edge midpoint. There are only 30 light marks and 12 midpoints, so

```math
17+2m\le30,\qquad 17-m\le12,\qquad m\in\lbrace5,6\rbrace.
```

For $m=6$, the other eleven tiles can use at most one extra light mark between them. We first count the edges they can occupy, then use a geometric test on opposite edges of a face. See [the six-tile case](#six-tiles-missing-every-midpoint).

For $m=5$, the other twelve tiles each contain a different edge midpoint. The proof follows points one fifth of a unit from each midpoint. A local test on one face forces some of these points into neighboring tiles. Propagating these implications eliminates the remaining assignments. See [the five-tile case](#five-tiles-missing-every-midpoint) and the [propagation rules](propagation.md). [Count](../../../SquarePacking/CubePacking/Seventeen/Count.lean#L76) · [Twelve owners](../../../SquarePacking/CubePacking/Seventeen/Accounting.lean#L114)

For the computer-assisted proof of $s_3(17)=3$, cite revision `f87a048` using the BibTeX key `karakus2026seventeencubes`. [Proof at this revision](https://github.com/Hakkush-07/square-packing/blob/f87a04859c27c63857464c8253254f3d59316ed0/results/finite-cube-packing.md#seventeen-cubes-and-the-42-marks) · [Verification commands](https://github.com/Hakkush-07/square-packing/blob/f87a04859c27c63857464c8253254f3d59316ed0/docs/verification.md#side-three) · [BibTeX](../../../papers/citations.bib)

## The corner patch

A tile that misses every edge midpoint and has a centre coordinate of absolute value at least $1/2$ occupies a corner. Reflect the centre into the positive octant. Lean proves that the tile contains the following square and its two coordinate permutations.

```math
[1/2,31/40]^2\times\lbrace1/2\rbrace.
```

The [corner-patch theorem](../../../SquarePacking/CubePacking/SideThree/Patch.lean#L19) follows by convexity from seven vertices. A [chord estimate](../../../SquarePacking/CubePacking/Geometry/Sections.lean#L228) with length $2(\sqrt2-1)$ handles the three vertices adjacent to the shared corner. The opposite vertices require two additional arguments.

- With two small centre coordinates, missing the vertex and both nearby edge midpoints would violate three distinct facet constraints. A weighted sum rules this out. The checker tests [6,962 regions](../side-three-covers/triangle.txt). Lean proves the [passage from the weights to the geometric conclusion](../../../SquarePacking/CubePacking/SideThree/Patch/Triangle.lean#L29).
- With one small coordinate, the segment from a midpoint to the opposite vertex is oblique. Eliminating the longitudinal coordinate gives [two inequalities for the direction cosines](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Scalar.lean). The [oblique checker](../oblique/README.md) tests the polynomial identities and Bernstein coefficients. Lean proves [why the resulting estimates suffice](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Tree.lean).

The [triangle generator](../../generators/seventeen/seventeen_triangle.py) and [oblique generator](../../generators/seventeen/seventeen_oblique.py) propose the certificates. The verification programs use the committed inputs, so regeneration is optional.

## Six tiles missing every midpoint

Suppose $m=6$. Among the six tiles, $a\in\lbrace 0,1\rbrace$ are central and the others occupy distinct corners. Each central tile takes at least three face centres. This leaves $b=2+a$ corners unoccupied by the six tiles. Call these corners *available*.

Of the eleven tiles meeting a midpoint, at least $11-(6-3a)=5+3a$ miss all face centres. Each has at most two light marks. The [incident-pair lemma](../../../SquarePacking/CubePacking/SideThree/Representatives.lean#L39) pairs one of its shifted marks with a midpoint it contains. This assigns each such tile a distinct edge pointing to an available corner.

Let $j$ count the edges joining two available corners, and $i$ the available corners with no available neighbor. The $b$ corners have $3b-j$ incident edges in all. At each isolated corner the [moving-point argument](#moving-points-at-a-corner) rules out using all three. Each nonisolated corner meets at least one of the $j$ edges, so

```math
5+3a\le3b-j-i,\qquad 2j+i\ge b.
```

If $a=1$, then $b=3$ and $j+i\ge2$. At most seven edges can be assigned, but eight are needed. If $a=0$, two available corners remain. They must be adjacent, since two isolated corners allow only four assignments. The five edges incident with this adjacent pair are all assigned. Each of the six other midpoint owners takes exactly one of the six face centres.

The adjacent corners lie on two common faces. For each face, take the tile owning its centre and the two assigned tiles at the opposite edges through the two corners. These triples of tiles are disjoint. Only one extra light mark is available, so at least one triple has no extra mark. The [opposite-edge test](#opposite-edges-of-a-face) makes that triple impossible.

### Moving points at a corner

If all three edges at an isolated available corner were assigned there, three edge tiles would take its three shifted marks. The opposite ends of the edges are all occupied by [corner patches](#the-corner-patch). Each tile either contains both its initial probes or satisfies a moving-point condition. In either event it contains at least one of the three initial probes. Since the tiles are disjoint, each takes exactly one, ruling out the first alternative. Follow three paths in each of the two cyclic orders around the corner. The [motion lemma](../../../SquarePacking/CubePacking/SideThree/Motion.lean#L57) forces each tile to meet at least one of two paths at every time. Disjointness makes the assignment unique, and connectedness keeps it fixed. The two orders impose [incompatible assignments](../../../SquarePacking/CubePacking/SideThree/Motion.lean#L118).

Lean also proves that the [two paths in edge coordinates](../../../SquarePacking/CubePacking/SideThree/LocalFrame.lean#L139) suffice. The [moving-point argument](motion.md) treats tilted cubes by an interval search and nearly horizontal ones by direct estimates. The two ranges meet when the second-largest absolute vertical component is $1/20$.

For the split-corner test, write $x\ge y\ge z\ge0$ for the sorted absolute centre coordinates relative to the container centre. The direction of the assigned edge has coordinate $z$. If the smaller transverse coordinate is below $0.4$, the two disk estimates restrict the remaining test to

```math
x>0.5,\qquad 0.34<y<0.4,\qquad 0\le z<0.194.
```

The reduction uses the absence of the other two assigned shifts and the exclusion of the patch at the opposite end of the edge. [Disk inequalities](../../../SquarePacking/CubePacking/SideThree/Split.lean#L169) · [Centre bounds](../../../SquarePacking/CubePacking/SideThree/Split.lean#L202)

Lean proves the [split-corner test](../../../SquarePacking/CubePacking/SideThree/Transverse.lean#L150) throughout this range. Both probes belong to the tile at every distance from $0$ to $2/25$. If a probe is missed, so is the point one unit below it, which lies in the opposite patch. The two misses contradict a [vertical chord estimate](../../../SquarePacking/CubePacking/SideThree/Transverse/Chord.lean#L104). To prove that estimate, the [search program](../../generators/seventeen/seventeen_transverse.py) proposes nonnegative weights for the wall and missed-point inequalities. The external checker verifies [191 regions across 12 cases](../side-three-covers/transverse.txt) with integer arithmetic. Lean proves [why the inequalities hold throughout each region](../../../SquarePacking/CubePacking/SideThree/Transverse/Sound.lean).

### Opposite edges of a face

Suppose a tile contains a face centre as its only light mark. Choose two opposite edges of that face. If the tile misses both midpoints, Lean proves that it meets a short segment on one of those edges or a parallel segment displaced outwards by $1/10$. With the face centre at $(1/2,0,0)$, the four possible segments are

```math
\lbrace(1/2,t,\pm1/2):|t|\le 7/40\rbrace,\qquad
\lbrace(3/5,t,\pm1/2):|t|\le 93/500\rbrace.
```

The [face test](../../../SquarePacking/CubePacking/Seventeen/FaceTest.lean#L23) uses a [377-node subdivision](../../../SquarePacking/CubePacking/Seventeen/FaceTest/Inner.lean#L44) near the container centre. The key case farther out compares two vertical lines separated by $207/500$. If the tile misses both shifted marks on one line, the unit chord test on the other line forces a hit at height $1/2$ or $-1/2$. The checker verifies [576 regions](../side-three-covers/face.txt) in 13 branches. Lean proves the [chord implication](../../../SquarePacking/CubePacking/Seventeen/FaceTest/Paired.lean#L46). The [certificate generator](../../generators/seventeen/seventeen_face.py) is optional.

Conversely, a tile assigned to an edge by its only light mark, a shifted vertex, [covers both segments](../../../SquarePacking/CubePacking/Seventeen/EdgeSegments.lean#L68) at that edge. This proof combines the corner chord estimates with [101 externally checked regions](../side-three-covers/segments.txt) across four branches proposed by a [second generator](../../generators/seventeen/seventeen_segments.py). Disjointness therefore [rules out the two opposite edge assignments](../../../SquarePacking/CubePacking/Seventeen/Six.lean#L64). Together with the finite checks, the moving-point lemma gives the [reduction to five tiles missing the midpoints](../../../SquarePacking/CubePacking/Seventeen/Six.lean#L125).

## Five tiles missing every midpoint

Most midpoint owners can be assigned either to an endpoint of the edge or to an incident face. A midpoint owner containing all three shifted marks at one endpoint of its edge already spends two of the three spare units, so at most one tile can do this. The [assignment argument](assignment.md) also accounts separately for tiles containing multiple face centres. For the remaining owners the local tests give corner or face assignments. These restrict which points can be occupied on neighboring edges.

If a tile has only two light marks and both are face centres, [one of those faces contains its unique midpoint](../../../SquarePacking/CubePacking/Seventeen/Roles.lean#L45). If it has no shifted mark and at most one face centre, Lean proves the [face assignment](../../../SquarePacking/CubePacking/Seventeen/Roles.lean#L62) using the same face test.

One part of the assignment proof is the [middle vertex lemma](../../../SquarePacking/CubePacking/Seventeen/EdgeSegments/Wing.lean#L60). In the [no-face case](assignment.md#no-face-centre), a tile that misses a particular shifted mark must contain the point one fifth of a unit from the midpoint on its edge. A rotation handles one sign of the offset. For the other sign, two chord bounds and convexity force the point. The [segment proof](../../../SquarePacking/CubePacking/Seventeen/EdgeSegments/Large.lean#L52) uses the same lemma.

Lean also proves the [corner extension](../../../SquarePacking/CubePacking/Seventeen/Extend.lean#L42) used in the five-tile case. In the reflected coordinates above, if the corner tile misses $(1/5,1/2,1/2)$, it contains $(257/250,1/2,1/2)$. The [chord estimate](../../../SquarePacking/CubePacking/SideThree/Patch/Long.lean#L42) allows one transverse offset of up to $1/5$. Its length $207/250$ is exactly the distance between these two points. The oblique generator supplies 52 additional regions for this estimate.

## Scope of verification

The [continuous reductions](README.md#continuous-reductions), exact integer searches and Lean proofs work together. The [five subdivisions](../side-three-covers/README.md) and [oblique coefficients](../oblique/README.md) supply the finite inputs. The table names the four geometric statements used by [the original normalized theorem](../../../SquarePacking/CubePacking/Seventeen.lean). The theorem `minimumSide_seventeen_of_checks` splits the paths into near-horizontal and tilted domains and reduces each corner assignment to its vertex and probe tests. Lean treats the external implications as hypotheses.

| Input | What the tile must do | Argument and programs |
| --- | --- | --- |
| [Motion](../../../SquarePacking/CubePacking/SideThree/LocalFrame.lean#L139) | Contain at least one of the two moving points at every time. | [Motion](motion.md) |
| [Cross](../../../SquarePacking/CubePacking/Seventeen/Cross.lean#L44) | Contain a point beyond the near corner if the extended opposite patch is missed. | [Cross-edge](cross.md) |
| [RoleGeometry.assign](../../../SquarePacking/CubePacking/Seventeen/Roles.lean#L17) | Admit a corner or face assignment when a shifted mark is present and the exceptional cases have been excluded. | [Assignment](assignment.md) |
| [Propagation](../../../SquarePacking/CubePacking/Seventeen/Relay.lean#L60) | Transfer ownership of the fifth points in `four`, `near` and `far`, and exclude two configurations with a second face centre in `eff`. | [Propagation](propagation.md) |

The [external checks](README.md) reproduce the finite searches. Lean proves the changes of coordinates for motion and cross-edge. The reductions to the searches, the analytic cases and the programs’ arithmetic are checked outside Lean.

Lean checks the [reduction by cube symmetries](../../../SquarePacking/CubePacking/Seventeen/Views.lean#L27) and proves that no assignment of edges to corners and faces satisfies all the rules. The [finite contradiction](../../../SquarePacking/CubePacking/Seventeen/Obstructions.lean#L26) uses 41,041 resolution steps checked by the Lean kernel. The [trace generator](../../generators/seventeen/seventeen.py) is optional.

Given the five finite covers, the oblique coefficient check, the [moving-point lemma](../../../SquarePacking/CubePacking/SideThree/Motion.lean#L57) and [six local geometric implications](../../../SquarePacking/CubePacking/Seventeen/Relay.lean#L78), Lean proves the [minimum side for 17](../../../SquarePacking/CubePacking/Seventeen.lean#L37), the [full interval](../../../SquarePacking/CubePacking/Seventeen.lean#L42) and the [deletion bound](../../../SquarePacking/CubePacking/Seventeen.lean#L47). The [independent proofs](../../../docs/verification.md#checking-a-side-three-result-on-its-own) need only the orientation check for 19 cubes and no external input for 22.

The [16-cube verification guide](../sixteen/README.md) describes the additional ownership and common-face arguments for the proposed bound at 16.
