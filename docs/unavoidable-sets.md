# Unavoidable sets in finite boxes

[All results](../README.md#results) · [Notation](notation.md) · [Piercing density](piercing-density.md) · [Finite cube packings](finite-cube-packing.md) · [Lean library](../SquarePacking/Piercing.lean) · [Verification](verification.md)

How few points can we mark in a box so that every unit cube placed inside it contains a mark? Such a set is **unavoidable**. The cubes may rotate freely. In a cube of side two the centre alone meets every closed unit cube, yet eight marks are needed to hit every tile interior.

Write $\tau_d(L)$ for the minimum count with boundary hits allowed, $\tau_d^\circ(L)$ for interior hits and $\tau_d^\ast(L)$ for the infimum of the mass in the fractional problem. Put $L_0=2+1/\sqrt2$.

| Question | Result | Proof coverage |
| --- | --- | --- |
| [What changes at a boundary?](#three-ways-to-count) | $\tau_d^\circ(L)=\lim_{h\downarrow0}\tau_d(L+h)$ | Lean |
| [How can marks rule out packings?](#how-marks-bound-packings) | $s_d(n)<L$ implies $n\le\tau_d^\ast(L)\le\tau_d(L)\le\tau_d^\circ(L)$ | Lean |
| [What comes after eight marks?](#why-nine-and-ten-are-skipped) | $\tau_3(L_0)=8$ and $\tau_3(L)=11$ for $L_0<L\le2.708$ | Lean |
| [When does the grid suffice?](#beyond-a-perfect-grid) | For $d=2,3$, $m^d$ marks suffice through side $2+(m-1)/\sqrt2$ | Lean |
| [When is one point enough?](#other-finite-bounds) | Through side $38/25$ in all dimensions, and at side two for closed hits through dimension seven | Lean, with two external checks for the dimension-seven bound |
| [What happens at sides three and four?](#cubes-of-sides-three-and-four) | $\tau_3(3)\le21$, $\tau_3^\circ(3)=27$, $\tau_3^\circ(4)=64$ | Lean |
| [How little mass can pierce every tile at side three?](#fractional-piercing-at-side-three) | $52/3\le\tau_3^\ast(3)\le18$ | Lean proves the lower bound and left continuity. The upper bound uses the 42-mark orientation check. |
| [How many ordinary marks at side three?](#twenty-marks-at-side-three) | $\tau_3(3)=20$, also for cubes with a coordinate-parallel edge | Lean with exact arithmetic, finite incidence and interval checks |
| [Can fewer marks suffice at side four?](#between-52-and-59-marks-at-side-four) | $52\le\tau_3(4)\le59$, $\tau_3^\ast(4)\ge48$ | Draft |
| [How long does one interior mark per planar cell suffice?](#integer-sides-in-the-plane) | The drafts place the first failure between sides 9 and 16 inclusive. At nine they give 81–84 marks. | Lean covers equality through four. The larger bounds are draft claims. |

**Proof coverage.** Lean links below identify formal results and their hypotheses. Sections marked **Draft** report working manuscripts that still need independent review. Their full texts and supporting computations are unavailable in this repository. The [density results](piercing-density.md) explain what happens as the box grows.

## Three ways to count

Fix $d\ge1$ and $L\ge1$. The container is $[0,L]^d$. Every test tile is a closed unit hypercube contained in the box, even when only interior hits count.

| Quantity | What we minimize | Lean definition |
| --- | --- | --- |
| $\tau_d(L)$ | Number of marks meeting every closed tile | [closedNumber](../SquarePacking/Piercing/Numbers.lean#L35) |
| $\tau_d^\circ(L)$ | Number of marks meeting every tile interior | [interiorNumber](../SquarePacking/Piercing/Numbers.lean#L39) |
| $\tau_d^\ast(L)$ | Total mass of a nonnegative finite Borel measure giving each closed tile mass at least one | [fractionalNumber](../SquarePacking/Piercing/Fractional.lean#L25) |

The first two minima are attained. The third quantity is an infimum. Marks or mass outside the box can always be discarded. [Finite covers](../SquarePacking/Piercing/Compactness.lean#L84) · [Attainment](../SquarePacking/Piercing/Numbers.lean#L42)

The interior number is the **right-hand limit** of the closed number. In fact, for each fixed $L$ there is an $\varepsilon>0$ such that

```math
\tau_d(L+h)=\tau_d^\circ(L+h)=\tau_d^\circ(L)
\qquad (0<h\le\varepsilon).
```

To see one inequality, shrink a closed hitting set from the larger box. Each tile in the original box expands to contain a concentric unit tile. Pulling a hit of that smaller tile back gives a point strictly inside the original tile. For the reverse inequality, fix an optimal interior hitting set. If it failed in arbitrarily slightly larger boxes, a sequence of missed placements would have a convergent subsequence. The limiting placement would fit in the original box, and any interior hit there would persist along the subsequence. [Dilation](../SquarePacking/Piercing/Transfer.lean#L17) · [Compactness](../SquarePacking/Piercing/Compactness.lean#L73) · [Right-hand limit](../SquarePacking/Piercing/Transfer.lean#L31)

## How marks bound packings

Write $s_d(n)$ for the least side length of a box holding $n$ unit $d$-cubes with disjoint interiors. An upper bound on piercing can rule out a packing.

```math
s_d(n)<L \quad\Longrightarrow\quad
n\le\tau_d^\ast(L)\le\tau_d(L)\le\tau_d^\circ(L).
```

The strict inequality matters. Starting from a packing below side $L$, move the centres apart by a common dilation while keeping the tiles at unit size. The resulting closed tiles fit inside the box and are disjoint, so their masses add. A set of ordinary marks is a measure with one unit of mass at each point. For interior hits, disjoint interiors already suffice at side $L$ itself. [Separation](../SquarePacking/HypercubePacking/Separation.lean) · [Fractional bound](../SquarePacking/Piercing/Fractional.lean#L105) · [Unit point masses](../SquarePacking/Piercing/Fractional.lean#L65) · [Interior count](../SquarePacking/Piercing/Numbers.lean#L110)

The implication also works across dimensions. If $s_d(n)<L$ in dimension $d\ge1$, then for every integer $e\ge0$,

```math
\tau_{d+e}(L)\ge n\,\tau_e(L).
```

Take the product of each of the $n$ separated tiles with $[0,L]^e$. Marks in each product must project to an unavoidable set in dimension $e$, and the products are disjoint. [Projection proof](../SquarePacking/Piercing/Product.lean) · [Transfer theorem](../SquarePacking/Piercing/Transfer.lean#L52)

## Why nine and ten are skipped

Put $L_0=2+1/\sqrt2$. The [first two jumps](../SquarePacking/Piercing/Eleven.lean#L45) take the minimum from one to eight, then directly from **eight to eleven**.

```math
\begin{aligned}
\tau_3(L)&=1 &&(1\le L\le2),\\
\tau_3(L)&=8 &&(2<L\le L_0),\\
\tau_3(L)&=11 &&(L_0<L\le2.708).
\end{aligned}
```

For $L>2$ the eight closed corner cubes are disjoint. Up to $L_0$ the eight points of $\lbrace 1,1+1/\sqrt2\rbrace^3$ meet every tile, including tilted ones. The proof combines a rounding argument away from the walls with chord and section estimates near them. [Grid construction](../SquarePacking/Piercing/Grid.lean#L99) · [Exact interval](../SquarePacking/Piercing/GridBounds.lean#L52)

Beyond $L_0$, put a test cube in each outer slab of thickness one, one against each face. Its section parallel to the face is a unit square turned through $45^\circ$ about the face centre. These six tests miss all eight corner cubes. Any point hitting one of them misses the two outer slabs along at least one coordinate axis. The tests against those two opposite faces therefore require two more distinct marks. This accounts for three extra marks beyond the original eight. [Tilted test cubes](../SquarePacking/Piercing/Jump/Diamond.lean) · [Counting proof](../SquarePacking/Piercing/Jump.lean#L33) · [Gap theorem](../SquarePacking/Piercing/GridBounds.lean#L66)

### Where to place the eleven marks

At side $2.708$, take the container centre as the origin and put $h=0.354$. Mark the eight vertices of $[-h,h]^3$ and the three edge midpoints

```math
(h,h,0),\qquad (0,-h,h),\qquad (-h,0,-h).
```

![The eight vertices of the inner cube, then the same vertices with three edge midpoints in orange](assets/eight-to-eleven.svg)

Each of the six faces of the inner cube contains exactly one of the new marks. On opposite faces the selected edges run in different directions. This geometry matters because the face diagonals now have length $0.708\sqrt2>1$. Two opposite vertices can lie beyond opposite faces of a tilted tile. If that happens, a tile axis is almost parallel to the diagonal. In coordinates along the two diagonals, the proof shows that a tile missing the vertices must then contain one of the midpoints. [Coordinates](../SquarePacking/Piercing/Eleven/Marks.lean#L43) · [Diagonal estimates](../SquarePacking/Piercing/Eleven/Eliminate.lean) · [All placements](../SquarePacking/Piercing/Eleven/Placement.lean#L34)

By monotonicity, eleven marks suffice at every smaller side. Together with the lower bound, this gives the [exact interval](../SquarePacking/Piercing/Eleven.lean#L23). The construction certifies the value through $2.708$. The interval may extend further.

**At the jump itself, $\tau_3(L_0)=8$ and $\tau_3^\circ(L_0)=11$.** The [right-hand limit](#three-ways-to-count) explains the difference. In fact $\tau_3^\circ(L)=11$ for $L_0\le L<2.708$. [Interior interval](../SquarePacking/Piercing/Eleven.lean#L30) · [Endpoint](../SquarePacking/Piercing/Eleven.lean#L36)

## Beyond a perfect grid

One point per grid position often suffices. In dimensions $d=2,3$ and for every integer $m\ge1$,

```math
L\le 2+\frac{m-1}{\sqrt2}
\quad\Longrightarrow\quad
\tau_d(L)\le m^d.
```

Use the Cartesian product of $m$ equally spaced marks per axis, starting at 1 with step $1/\sqrt2$. If the box is smaller, discard marks outside it. For $m=1,2,3,4$ the range extends strictly beyond $m$. As soon as $L>m$, tiny gaps separate the $m^d$ grid tiles, forcing a distinct mark for each one. [Planar grid](../SquarePacking/Piercing/Grid/Plane.lean) · [Both dimensions](../SquarePacking/Piercing/GridBounds.lean#L20)

For integers $d,m\ge2$, if $L>m+1/\sqrt2$ then $\tau_d(L)>m^d$. To see why, leave a gap of width $1/\sqrt2$ after the first unit interval of the grid on each axis. An extra tile turned through $45^\circ$ in two coordinates fits between the grid tiles. The resulting packing fits at side $m+1/\sqrt2$, so at every larger side it forces at least $m^d+1$ marks. [Packing and transfer](../SquarePacking/Piercing/Jump/Necessary.lean#L130)

In three dimensions the number of extra marks grows with $m$. A [first family of tests](../SquarePacking/Piercing/Steps.lean#L34) gives the first bound below. [Shifting the tests](../SquarePacking/Piercing/Steps.lean#L40) gives the second.

```math
\begin{aligned}
\tau_3(L)&\ge m^3+3(m-1) &&(L>m+1/\sqrt2),\\
\tau_3(L)&\ge m^3+3m &&(L>m+2\sqrt2/3).
\end{aligned}
```

For $m=2$ the second bound requires fourteen marks. In each of the six outer slabs, shift the tilted test cube in two opposite directions by $1/(3\sqrt2)$ parallel to the face. The twelve tests miss the corner cubes. A mark hitting both tests in one slab belongs to no other slab. Otherwise it hits at most one test in each of at most two slabs. Six extra marks are therefore necessary. [Displaced tests](../SquarePacking/Piercing/Jump/Fourteen.lean#L142)

To pass from two to $m$, reserve a subbox just above the relevant threshold for two and add $m-2$ separate unit intervals on each axis. The new grid cells each need a mark, and each of the $3(m-2)$ added slabs admits a tilted test disjoint from those cells. [Grid count](../SquarePacking/Piercing/Jump/Extension.lean) · [Additional marks](../SquarePacking/Piercing/Jump/Lift.lean)

## Other finite bounds

| Result | Lean proof |
| --- | --- |
| $\tau_1(1)=1$, $\tau_1(L)=\lceil L\rceil-1$ for $L>1$, and $\tau_1^\circ(L)=\lfloor L\rfloor$ for $L\ge1$. | [Intervals](../SquarePacking/Piercing/Line.lean#L53) |
| For $d=2,3$ and integers $1\le m\le4$, $\tau_d^\circ(m)=m^d$ and $\tau_d(L)=m^d$ for $m<L\le2+(m-1)/\sqrt2$. | [Grid bounds](../SquarePacking/Piercing/GridBounds.lean#L34) |
| $\tau_2(L)\ge5$ for $L>L_0$. | [Four corners and a diamond](../SquarePacking/Piercing/Jump.lean#L22) |
| In every dimension, $\tau_d(L)=\tau_d^\circ(L)=1$ for $1\le L\le38/25$. | [Common centre](../SquarePacking/Piercing/Center.lean#L16) |
| $\tau_d(2)=1$ through dimension seven, given the two [external cover checks](../verification/external/dimension-seven/README.md). | [Computer-assisted centre theorem](../SquarePacking/Piercing/Center.lean#L28) |

## Cubes of sides three and four

At side three, the centre, vertices and edge midpoints of the central unit cube give a formally verified 21-mark cover. The 20-mark construction below sharpens this bound. Requiring the mark to lie in the tile interior raises the minimum to 27 at side three. At side four the interior minimum is 64. [21-point construction](finite-cube-packing.md#why-22-cubes-need-side-three) · [Twenty-mark argument](#twenty-marks-at-side-three) · [Lean witnesses at side three](../SquarePacking/Piercing/SideThree.lean) · [Grid theorem](../SquarePacking/Piercing/GridBounds.lean#L39)

### Fractional piercing at side three

A single nonnegative measure that gives every closed unit cube mass at least one must have total mass at least $52/3$. The known 42-mark construction gives a measure of mass 18. The exact fractional piercing number lies between them. [Paper](../papers/fractional-piercing-at-side-three.pdf) · [LaTeX](../papers/fractional-piercing-at-side-three.tex)

For the lower bound, give weights to a family of moving test cubes. Every admissible measure must charge each test. If the weighted number of cubes containing any fixed point has limit superior at most one, integration gives the sum of the test weights as a lower bound on the mass. This works even for atoms at boundary points. With one diagonal prism the test weights sum to $225/13>17$. For the sharper bound, put the origin at the centre. When the smallest absolute coordinate is $1/2$ and the other two exceed it, at most eleven of twelve possible hits from two prism shapes can occur. This improves the bound by $1/39$. [Averaging lemma](../SquarePacking/Piercing/Fractional/Averaging.lean) · [Eleven-hit lemma](../SquarePacking/Piercing/SideThree/Prisms.lean)

The simpler bound already explains a limitation of packing arguments. If 17 cubes fit below side three, one can separate their closed tiles at side three. Counting one unit of mass per tile would give a contradiction only from a measure of mass strictly below 17. In fact $\tau_d^\ast$ is [left-continuous for $L>\sqrt d$](../SquarePacking/Piercing/Fractional/Continuity.lean). Thus $\tau_3^\ast(L)>17$ for all $L$ sufficiently close to three from below, even if one chooses a different measure for each side. The 42-mark construction does exclude 19 cubes. It puts mass $1/3$ on each of 30 marks and $2/3$ on each of 12 edge midpoints. [42-mark proof](finite-cube-packing.md#why-19-cubes-need-side-three) · [Orientation check](../verification/external/side-three-covers/README.md)

Lean constructs the [moving cubes](../SquarePacking/Piercing/SideThree/Orbits.lean) and proves all eight rows of the [incidence table](../SquarePacking/Piercing/SideThree/Orbits/Table.lean). At the centre, two opposite motions about one diagonal suffice. Both [lower bounds](../SquarePacking/Piercing/SideThree/FractionalLower.lean) are unconditional. Only the upper endpoint uses the independent orientation certificate. [Verification guide](verification.md#fractional-piercing-at-side-three)

### Twenty marks at side three

**Computer-assisted result.** Twenty points suffice to meet every closed unit cube in a cube of side three, and every set of nineteen misses a tile. The minimum is also twenty if each tile must have at least one edge parallel to a coordinate axis. The choice of axis may vary from tile to tile. [Proof guide](../verification/external/twenty-marks/proof.md) · [Replay and expected counts](../verification/external/twenty-marks/README.md)

For the upper bound use the following set in $[-1.5,1.5]^3$. The signs within each group are independent and the coordinate order is fixed.

```math
\begin{gathered}
(0,0,0),\quad (-0.5,0,0),\\
(-0.172,\pm0.5,\pm0.61),\quad (\pm0.5,\pm0.62,0),\quad (0.586,0,\pm0.5),\\
(-0.586,\pm0.5,\pm0.61),\quad (0.5,\pm0.5,\pm0.5).
\end{gathered}
```

**Why nineteen fail.** Classify each mark by its relation to the faces, edges and vertices of the central unit cube. Each outer slab needs at least seven marks. Small tilts give necessary labels at each end of a missing edge. Two enumerations implement these constraints independently. One uses symmetry and leaves three layouts. The other keeps all placements and leaves 36 layouts with 252 compatible labellings. In every survivor the two face marks can be put on the negative $x$ and $y$ faces. A small rotation about $z$, followed by a translation, then misses all nineteen points. The lower bound using only coordinate-parallel edges has 744 additional one-face labellings. The [cell search](../verification/external/twenty-marks/cells.py) excludes all of them using six planar tests in signed coordinate views. [Lower-bound deductions](../verification/external/twenty-marks/proof.md#why-nineteen-marks-fail) · [Lean proof of the two-face rotation](../SquarePacking/Piercing/SideThree/Twenty/Escape.lean)

**Why twenty suffice.** For a tile with a coordinate-parallel edge, project the marks in its unit slab onto the other two axes. The resulting planar tests close in 30 angular intervals. For a freely rotated tile the proof uses inscribed balls, disks and chords to reduce the possible centres. After 1,364 terminal centre boxes, any missed tile would have to lie with its centre in one of five regions. In each region an interval search tries the possible violated faces of every tested mark. All five searches close. [Planar check](../verification/external/twenty-marks/parallel.py) · [Geometric estimates](../verification/external/twenty-marks/geometry.md) · [All-orientations argument](../verification/external/twenty-marks/proof.md#covering-freely-rotated-cubes)

Lean proves both minima from the same five checked inputs. It turns the slab incidences into a missed cube with a coordinate-parallel edge, then proves the centre and orientation reductions for the twenty-point cover. The [external checks](../verification/external/twenty-marks/README.md) cover the real inequalities, integer labels, centre boxes, chord widths and rotation searches. The earlier 21-point cover has a complete Lean proof. [20-point theorem](../SquarePacking/Piercing/SideThree/Twenty.lean) · [Verification boundary](../verification/external/twenty-marks/README.md#what-lean-proves) · [21-point construction](finite-cube-packing.md#why-22-cubes-need-side-three)

### Between 52 and 59 marks at side four

**Draft.** Three arguments concern different ways of counting at side four.

- **Ordinary lower bound.** The proposed $\tau_3(4)\ge52$ combines the planar lower bound of 14 on unit slabs, the lower bound of 20 in overlapping side-three boxes and tilted test cubes. The incidence count distinguishes twenty types of mark. Each contributes at most 408 towards a demand of 20,832. This argument still works with a coordinate-parallel edge required on each test cube.
- **Construction.** Sixteen parallel lines carry four marks each, except for five lines carrying three. The proposed proof that all 59 marks suffice uses tetrahedra in the middle and planar tests at the walls, with rational checks for the thin regions between them. This would give $s_3(60)=4$ directly, independently of the [transfer from planar packings](cubic-asymptotics.md#what-the-transfer-gives-at-side-three). The [weighted-plane method](finite-cube-packing.md#weighted-parallel-planes) reaches 58 cubes, but it uses a measure in place of a finite point set.
- **Fractional lower bound.** The draft gives $\tau_3^\ast(4)\ge48$ for all finite nonnegative Borel measures. It averages seven families of test cubes over signed permutations of the coordinates. Their total weight is 48 and the pointwise upper limit of the coverage is at most one. Integrating and applying reverse Fatou gives the proposed estimate. The incidence argument for 52 uses whole marks.

The 59-mark set would also constrain any packing of 59 tiles below side four. After separating the tiles, each must contain exactly one mark of every signed permutation of the set about the container centre. During any continuous motion of the marks that preserves piercing, each mark must stay assigned to its original tile.

## Integer sides in the plane

**Draft.** The proposed lower bound for closed squares at every integer $n\ge3$ is

```math
\tau_2(n)\ge n^2-\left\lceil\frac n2\right\rceil.
```

The draft gives equality through seven. For interior hits, the $n^2$ open unit cells already force $n^2$ marks. The table combines the proposed bounds with the [Lean grid results](../SquarePacking/Piercing/GridBounds.lean#L39), which establish the interior row through four and the closed row through two.

| Side $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Closed $\tau_2(n)$ | 1 | 1 | 7 | 14 | 22 | 33 | 45 | 60–64 | 76–84 |
| Interior $\tau_2^\circ(n)$ | 1 | 4 | 9 | 16 | 25 | 36 | 49 | 64 | 81–84 |

The upper bound of 84 in the closed row follows from the interior construction. The draft credits [Bašić and Slivková](https://doi.org/10.1016/j.dam.2018.03.048) with the interior values through seven and earlier upper bounds. Related constructions include [Friedman’s 14 marks](https://erich-friedman.github.io/papers/squares/squares.html) and [Bentz’s unavoidable sets](https://arxiv.org/abs/1606.03746).

For the lower bound, rotate a unit grid cell slightly. Away from corners, a cell without an interior mark must have marks on opposite edges, counting the container walls for free. Counting runs of such cells forces many columns to align. The allowed offsets of neighbouring columns decrease from left to right. A square at $30^\circ$ supplies the final obstruction for even $n$.

For the upper bound at eight, put the following marks in $[0,8]^2$, with all decimals exact.

```math
\big(0.5125+0.93j+0.465(i\bmod 2),\quad 0.913+0.882i\big),
\qquad 0\le i,j\le7,\quad i,j\in\mathbb Z.
```

The staggered array has horizontal spacing $0.93$ and squared diagonal spacing $0.994149$. The draft uses short triangles in the middle and separate estimates at the four walls. Restriction to an integer rectangle of sides $1\le u,v\le8$ gives the proposed interior count $uv$. Expanding the side-eight array by $L/n$ and restricting it to $[0,L]^2$ gives $\tau_2(L)=\tau_2^\circ(L)=n^2$ whenever $1\le n\le8$ and $n<L\le1.001n$.

### Can 81 marks suffice at side nine?

**Draft.** Let $N$ be the first positive integer for which $\tau_2^\circ(N)>N^2$. The array at eight and the rectangle estimate below would give $9\le N\le16$. A separate 84-point construction at nine uses rational coordinates with denominator 10,000. Its proposed certificate tests 133 triangles and 33 pairs of marks near walls. **Whether 81 marks suffice remains open in these drafts.**

Any 81-mark solution must place one mark in each open grid cell. Write it as $(x_{ij},y_{ij})$ in column $i$ and row $j$, indexed from zero. The draft proposes three restrictions.

1. The sum over rows of the vertical spread $\max_i y_{ij}-\min_i y_{ij}$ exceeds $11/375$. The same holds for the sum of horizontal spreads over columns.
2. The marks cannot simultaneously have horizontal spacing at least $0.75$ in each row, vertical drift at most $0.10$ between horizontal neighbours, vertical spacing at least $0.85$ within columns and clearance at least $0.57$ from the top and bottom. The same holds with the axes exchanged.
3. Triangles of diameter at most one with vertices among the marks cannot cover their convex hull. This last obstruction uses an enumeration of local configurations. It rules out one method of certifying the array.

### A boundary correction for rectangles

**Draft.** For real $m,n>3$, the proposed lower bound on the number $K$ of marks hitting every closed unit square in an $m\times n$ rectangle is

```math
K\ge\frac2{\sqrt3}\big(mn-1.094(m+n)+1.0396\big).
```

This requires at least 257 marks at side 16 and 712 in a $9\times79$ rectangle. For every positive integer $n$ the draft deduces

```math
\tau_2^\circ(n)\ge
\max\left\lbrace n^2,\left\lceil\frac2{\sqrt3}(n-1.1)^2\right\rceil\right\rbrace.
```

Reflect the marks across lines half a unit from each wall. The resulting periodic pattern hits every aligned square. Tilted squares can still slip through near a reflection line. The proposed argument bounds the area of their possible centres using a strengthened version of the [planar triangle estimate](piercing-density.md#the-sharp-lower-bound), with separate calculations for walls and corners.
