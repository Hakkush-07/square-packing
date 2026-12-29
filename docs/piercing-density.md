# Piercing density

[All results](../README.md#results) · [Notation](notation.md) · [Unavoidable sets in finite boxes](unavoidable-sets.md) · [Lean library](../SquarePacking/Piercing.lean) · [Verification](verification.md)

How many marks per unit volume are needed to hit every unit cube, in every orientation, as the container grows? The answer $\rho_d$ is the same whether boundary hits count or each cube must contain a mark strictly inside. For fractional mass the limiting density is always one. In the plane the optimal density is **$2/\sqrt3$**.

Write $\tau_d(L)$, $\tau_d^\circ(L)$ and $\tau_d^\ast(L)$ for the [closed, interior and fractional counts](unavoidable-sets.md#three-ways-to-count) in $[0,L]^d$.

| Setting | Result | Proof coverage |
| --- | --- | --- |
| [Every dimension](#density-in-large-boxes) | Both ordinary counts divided by $L^d$ tend to $\rho_d$, the infimum of periodic densities. $\tau_d^\ast(L)/L^d$ tends to one. | Lean |
| [Plane](#piercing-unit-squares-in-the-plane) | $\rho_2=2/\sqrt3$ for arbitrary orientations, under both boundary conventions | Lean |
| [Periodic equality](#the-periodic-equality-case) | For closed hits the unit triangular lattice is the only periodic minimizer up to isometry. For interior hits every periodic cover has strictly larger density. | Lean |
| [Density in disks](#density-in-disks) | The minimum is $2/\sqrt3$ for either convention. For interior hits a nonperiodic set attains it. | [Lean proof](../SquarePacking/Piercing/Planar/Disk/Annuli.lean) · [Corollary 5](../papers/on-the-optimal-piercing-density-of-unit-squares.pdf#page=10) |
| [Dimension growth](#strict-increase-with-dimension) | $\rho_1=1<\rho_2\le\rho_3\le\cdots$ | Lean. Strict increase at every further step is a draft claim. |
| [Cubes in space](#the-lower-bound-in-space) | $1.20113<\rho_3\le42\sqrt3/(85-14\sqrt{10})\approx1.78614$ | Drafts. The lower bound uses geometric arguments and numerical checks. |
| [Single lattices in space](#seven-points-per-period) | The proposed minimum is 2, larger than the density of a seven-point periodic construction. | Draft |
| [Higher dimensions](#upper-bounds-in-high-dimensions) | $\rho_d\le(1/2+o(1))d^2\log d$ | Draft |
| [Restricted constructions](#limits-on-tetrahedra-and-layers) | Additional lower bounds hold under specific tiling, lattice or layer hypotheses. | Drafts |

**Proof coverage.** The Lean links identify formal statements and their hypotheses. **Draft** identifies claims from working manuscripts that still need independent review. The full drafts and their accompanying computations are unavailable in this repository. Bounds for a restricted class of constructions apply only within that class.

## Density in large boxes

For each fixed $d\ge1$, closed and interior hits cost the same to leading order.

```math
\rho_d
=\lim_{L\to\infty}\frac{\tau_d(L)}{L^d}
=\lim_{L\to\infty}\frac{\tau_d^\circ(L)}{L^d}
=\sup_{L\ge1}\frac{\tau_d(L)}{L^d}.
```

The finite bounds control the boundary error. Write $x_+=\max(x,0)$.

```math
\rho_d (L-\sqrt d)_+^d
\le \tau_d(L)\le \tau_d^\circ(L)
\le \lfloor\rho_d L^d\rfloor.
```

For the lower estimate, compare two ways of dividing a large box. Disjoint subboxes each need their own marks. Overlapping subboxes of side $a>\sqrt d$, with step $a-\sqrt d$, suffice to hit every tile because its width in each coordinate is at most $\sqrt d$. Letting the box grow removes the rounding error in the two counts. The upper estimate for interior hits follows from the [right-hand limit](unavoidable-sets.md#three-ways-to-count). [Disjoint boxes](../SquarePacking/Piercing/Density/Disjoint.lean) · [Overlapping boxes](../SquarePacking/Piercing/Density/Boxes.lean) · [Finite bounds](../SquarePacking/Piercing/Density/Bounds.lean#L107) · [Both limits](../SquarePacking/Piercing/Density/Limits.lean#L38)

There is also a **periodic characterization**. Repeat finitely many marks under a countable group of translations with a fundamental cell of positive finite volume. If the copies hit every unit cube in all of space, the number of representatives divided by the cell volume is at least $\rho_d$. Averaging over translations proves this inequality. Repeating optimal finite sets with the same step $a-\sqrt d$ gives periodic covers approaching $\rho_d$. Thus $\rho_d$ is the infimum of periodic piercing densities. [Translation average](../SquarePacking/Piercing/Density/Average.lean) · [Periodic construction](../SquarePacking/Piercing/Density/Repeat.lean) · [Infimum theorem](../SquarePacking/Piercing/Density.lean#L108)

Finally, $\rho_1=1$ and $\rho_d$ is [nondecreasing in $d$](../SquarePacking/Piercing/Density/Limits.lean#L69). Fractional piercing satisfies $(\lceil L\rceil-1)^d\le\tau_d^\ast(L)\le L^d$ for $L>1$. Thus $\tau_d^\ast(L)/L^d\to1$ and $\tau_d(L)/\tau_d^\ast(L)\to\rho_d$. [Dimension one](../SquarePacking/Piercing/Density/Limits.lean#L60) · [Fractional bounds](../SquarePacking/Piercing/Density/Fractional.lean) · [Ratio limit](../SquarePacking/Piercing/Density/Limits.lean#L47)

## Piercing unit squares in the plane

**Paper** · [*On the optimal piercing density of unit squares*](../papers/on-the-optimal-piercing-density-of-unit-squares.pdf) · [LaTeX](../papers/on-the-optimal-piercing-density-of-unit-squares.tex)

Let $U_n$ be the family of all open unit squares that fit in a square of side $n$. Its piercing number $\pi(U_n)$ is the smallest number of points that hit every member. This is exactly the [interior convention](../SquarePacking/Piercing/Numbers.lean#L26) used here. A point on a tile boundary does not hit that open tile. The closure of any such tile is still contained in the closed box.

```math
\boxed{\lim_{n\to\infty}\frac{\pi(U_n)}{n^2}
= \rho_2 = \frac{2}{\sqrt3}.}
```

The [integer-side limit](../SquarePacking/Piercing/Planar.lean#L52) proves the conjecture in Section 6 of Bašić and Slivková’s [*On optimal piercing of a square*](https://people.dmi.uns.ac.rs/~bojan.basic/papers/square_pak%20new.pdf#page=17) ([Discrete Applied Mathematics, 2018](https://doi.org/10.1016/j.dam.2018.03.048)). The [density theorem](../SquarePacking/Piercing/Planar.lean#L31) also covers real side lengths and closed hits. Lean proves both theorems without external computations.

For every real $L\ge1$ the [finite bounds](../SquarePacking/Piercing/Planar.lean#L39) give a boundary error of at most order $L$.

```math
\frac{2}{\sqrt3}(L-\sqrt2)_+^2
\le \tau_2(L)\le \tau_2^\circ(L)
\le \left\lfloor\frac{2L^2}{\sqrt3}\right\rfloor .
```

### A lattice that hits every square

Draw horizontal rows of marks one unit apart within each row. Shift each successive row half a unit to the right and put it $\sqrt3/2$ units above the last. Each mark accounts for area $\sqrt3/2$.

![Three rotated unit squares on the triangular lattice. Their hits are orange.](assets/triangular-piercing.svg)

Take a lattice triangle containing the centre of the square. In coordinates centred on the square and parallel to its sides, suppose all three vertices are outside. The triangle has diameter one, so two vertices cannot lie beyond opposite sides. After reflections, each vertex must satisfy $x>1/2$ or $y>1/2$. If all violate the same side, their convex hull misses the origin. If both violations occur, every vertex has $x,y>-1/2$, so all three satisfy $x+y>0$. Again the centre cannot be in their convex hull.

This gives a closed hit in every orientation. The general comparison of finite boxes then gives the upper bound for interior hits too. [Diameter lemma](../SquarePacking/Piercing/Planar/Lattice/Geometry.lean#L48) · [Triangular cells](../SquarePacking/Piercing/Planar/Lattice/Cells.lean#L58) · [Periodic cover](../SquarePacking/Piercing/Planar/Lattice.lean#L78)

### The sharp lower bound

Suppose a periodic set hits every closed unit square. Write $N$ for the number of marks in one cell and $V$ for the cell area. For a lower bound on $\rho_2$ it suffices to consider square cells of side $r>4$ with distinct representatives in $[0,r)^2$. This [reduction](../SquarePacking/Piercing/Density.lean#L98) repeats large finite covers and merges coincident representatives.

**Choosing triangles.** Every point is within $1/\sqrt2$ of a mark, as we see by centring a test square there. Start with a chord joining two marks on an empty circle and slide the centre along its perpendicular bisector. At each [extreme position](../SquarePacking/Piercing/Planar/Periodic/Faces/Circle.lean#L84) a third mark is on the circle. If several marks tie, draw a [fan](../SquarePacking/Piercing/Planar/Periodic/Faces/Fan.lean#L121) from the lexicographically first mark of the cyclic polygon. Translations preserve this choice. Each retained edge has [exactly one incident triangle on each side](../SquarePacking/Piercing/Planar/Periodic/Faces/Triangulation.lean#L86).

**Counting faces.** Assign each triangle to its middle vertex in lexicographic order. At every vertex the upward and downward vertical rays pick out [exactly two such triangles](../SquarePacking/Piercing/Planar/Periodic/Faces/Star.lean#L75), using a half-open convention when a ray follows an edge. This gives [$2N$ triangles per period](../SquarePacking/Piercing/Planar/Periodic/Faces/FaceCount.lean#L35). Their [disjoint interiors](../SquarePacking/Piercing/Planar/Periodic/Faces/AreaBound.lean#L74) give a total area of at most $V$, which suffices for the estimate.

**Moving a square.** Let a test square contain $k$ marks. Count $e$ edges with both endpoints inside and $m$ triangles with all three vertices inside. The [induced graph inequality](../SquarePacking/Piercing/Planar/Periodic/Graph/Euler.lean#L75) is $e-m\le k-1$, even when the graph is disconnected. Here $k\ge1$ because the set hits every test square.

To see the count, orient each edge and assign it a real flow, with equal incoming and outgoing totals at each vertex. The space of such flows has dimension at least $e-k+1$, since the $k$ balance equations sum to zero. A [signed ray count](../SquarePacking/Piercing/Planar/Periodic/Graph/Ray.lean) gives a value in each selected face. Across an edge the value changes by its flow. On a side whose third vertex is outside the square, we can follow a segment to that vertex without crossing a selected edge, so the value there is zero. Thus $m$ face values determine the flow, giving [the required dimension bound](../SquarePacking/Piercing/Planar/Periodic/Graph/EdgeFlow.lean#L94).

**Averaging.** For each vertex of a triangle $T$, consider the region of centres of test squares containing that vertex. Write $S(T)$ for the sum of the three pairwise overlap areas of these regions minus twice the triple overlap, averaged over square orientations. [Integrating the graph inequality](../SquarePacking/Piercing/Planar/Periodic/Sweep.lean) over translations and rotations gives $\sum_T S(T)\le 2(N-V)$. Across a long edge, the two empty disks cannot jointly contain a closed unit square in their interiors. This gives [signed edge corrections](../SquarePacking/Piercing/Planar/Charge/Edge.lean) with total $\sum_T P(T)\le0$.

Lean proves the [sharp triangle inequality](../SquarePacking/Piercing/Planar/Triangle.lean#L103), including its [numerical endpoint estimates](../SquarePacking/Piercing/Planar/Triangle/Endpoints.lean), with equality precisely for the unit equilateral triangle.

```math
\mathrm{area}(T)+S(T)+P(T)\ge 1-\frac{\sqrt3}{4}.
```

Summing the local inequality gives $2N(1-\sqrt3/4)\le V+2(N-V)=2N-V$, hence $N/V\ge2/\sqrt3$. The lattice construction attains the bound.

### The periodic equality case

For closed hits, [every periodic minimizer](../SquarePacking/Piercing/Planar.lean#L59) is the unit triangular lattice up to rigid motion. This includes skew period cells. We can [enlarge the period](../SquarePacking/Piercing/Planar/Periodic/Equality/Enlarge.lean#L171) without changing the marked set. Minimality rules out two representatives of a single orbit.

Equality forces [every face to be unit equilateral](../SquarePacking/Piercing/Planar/Periodic/Mesh.lean#L135). Reflecting one face repeatedly across its edges generates a whole triangular lattice of marks. Every nearest-neighbour pair is a Delaunay edge, so [distinct marks are at least one unit apart](../SquarePacking/Piercing/Planar/Periodic/Equality/UnitEdges.lean#L77). A unit square centred at any extra mark would contain a lattice point at distance at most $1/\sqrt2$. This [excludes all extra marks](../SquarePacking/Piercing/Planar/Periodic/Equality/Lattice.lean#L88) without a separate connectivity assumption.

**Interior hits behave differently.** The open square $(0,1)\times(-1/2,1/2)$ misses the standard triangular lattice. Two marks lie on its boundary, and the adjacent rows are too far away. Thus [every periodic set hitting all open unit squares](../SquarePacking/Piercing/Planar.lean#L73) has density strictly greater than $2/\sqrt3$, even though this is the limiting constant for the finite problem.

### Density in disks

What if we drop periodicity and count marks in a disk of radius $r$, divided by $\pi r^2$? [Averaging the finite lower bound](../SquarePacking/Piercing/Planar/Disk/Lower.lean) over all centres of a square of side $L$ inside the disk shows that the lower limit is at least $2/\sqrt3$. Take $r\to\infty$ first, then $L\to\infty$.

For interior hits, shrinking the lattice spacing to $\lambda<1$ gives a periodic set of density $`2/(\sqrt3\,\lambda^2)`$. We can approach the bound this way. To **attain** it, use triangular lattices in successive annuli with spacings tending to one from below. Overlap the annuli by enough to keep every square in the annulus assigned to its centre. The extra marks near the joins have density zero. [Corollary 5](../papers/on-the-optimal-piercing-density-of-unit-squares.pdf#page=10) gives the argument.

The [Lean proof](../SquarePacking/Piercing/Planar/Disk/Annuli.lean) gives convergence for the unit triangular lattice with closed hits and for a single nonperiodic set with interior hits. In the latter construction annulus $j$ uses spacing $(j+1)/(j+2)$ between radii $j^2-1$ and $(j+1)^2+1$. Counting [fundamental cells](../SquarePacking/Piercing/Planar/Disk/Cells.lean) controls the boundary error with every lattice based at the origin.

### Why the density exceeds one

An independent proof of the weaker bound $\rho_2\ge1.000019$ uses only the orientations $0^\circ$ and $\pm30^\circ$. For each orientation, the centres of squares hitting one fixed mark form a unit square. The three unions of these regions have total area at least $3(L-2)^2$ for $L\ge2$.

Whenever two marks are closer than $1.14$, in at least one of the three frames their two coordinate differences are at most $0.99$ in absolute value. If both differences are at most $0.9$, the overlap is at least $0.1^2$. If one exceeds $0.9$, the other is less than $0.7$ since $0.9^2+0.7^2>1.14^2$. The overlap is then at least $0.01\cdot0.3=0.003$. Removing one mark therefore loses at most $2.997$ in total area. Repeat until the surviving marks have disjoint open disks of radius $0.57$ around them. All those disks fit inside a square of side $L+1.14$. This gives

```math
3(L-2)^2\le 2.997\,\tau_2(L)+0.003\,\frac{(L+1.14)^2}{\pi\,0.57^2}.
```

Divide by $L^2$ and let $L$ tend to infinity. [Three frames](../SquarePacking/Piercing/Planar/Pairs/Frames.lean) · [Area lost per deletion](../SquarePacking/Piercing/Planar/Pairs/Budget.lean) · [Limit](../SquarePacking/Piercing/Planar/Pairs.lean#L48)

### A consequence in higher dimensions

For $d\ge2$ and $L>1$, a grid of disjoint unit cubes in the first $d-2$ coordinates gives the [product bound](../SquarePacking/Piercing/Planar/Products.lean). Combining it with the [sharp planar estimate](../SquarePacking/Piercing/Planar.lean#L44) gives

```math
\tau_d(L)\ge(\lceil L\rceil-1)^{d-2}\tau_2(L)
\ge(\lceil L\rceil-1)^{d-2}\frac{2}{\sqrt3}(L-\sqrt2)_+^2.
```

## Strict increase with dimension

Lean gives monotonicity in all dimensions and strict increase from one to two. For $m\ge3$ a **draft** argument proposes, for every $0<a\le1/2$,

```math
\rho_m\ge\frac{\rho_{m-1}+a}{1+c_m B_m a^2},
\qquad
c_m=\frac{\Gamma(m/2)}{\sqrt\pi\,\Gamma((m-1)/2)}.
```

Here $B_m$ is the volume of the Euclidean $m$-ball of radius $3\sqrt m/2$. A small enough $a$ makes the right side strictly larger than $\rho_{m-1}$.

Project the marks in a slab of width one onto its base. Every unit cube in the base is hit because its product with the width interval is a test cube in space. Try deleting marks near the lower face. A mark needed there must have a nearby partner just beyond the upper face, as one sees by sliding the test cube upwards. Averaging over directions bounds the cost of keeping such pairs. The proposed proof varies the width of the deletion region at each mark to handle clusters. It does not need the sharp planar constant.

## The lower bound in space

**Draft.** For unrestricted piercing in three dimensions, the proposed lower bound is

```math
\rho_3\ge
\frac{2/\sqrt3+0.09+0.002025\cdot1.14}{1+0.002025\cdot18.86}
>1.20113.
```

The projection argument now allows some unit squares to go unhit after deletion. Every missed square must contain both projections of a pair of marks. Distant projections fit together in fewer squares, so the estimate charges each pair according to its separation. The argument extends the [planar triangle estimate](#the-sharp-lower-bound) to larger circumradii and uses separate numerical bounds for triangles and for the sum over pairs.

Two earlier drafts proposed $\rho_3>1.184$ by a simpler estimate on pairs and $\rho_3>1.155$ using a planar refinement. The refinement quantifies how much area a periodic planar set loses when some marks are closer than one. With $M$ sites per period of area $V$ and nearest-neighbour distances $d_p$, it proposes

```math
V\le\frac{\sqrt3}{2}M-\frac2{75}\sum_p(1-d_p)_+ .
```

## Seven points per period

**Draft.** A periodic set can have several marks in one period cell. A translate of a full-rank lattice has one mark in a fundamental cell. The proposed comparison in three dimensions is

```math
\rho_3\le D_\ast=\frac{42\sqrt3}{85-14\sqrt{10}}
=1.78614055\ldots < 2.
```

The draft gives 2 as the **least density of a piercing lattice**, with equality only for the body-centred cubic lattice up to rigid motion. The proposed proof uses short vectors of the dual lattice to isolate planes and lines, then bounds determinants of the remaining short vectors. The attaining lattice consists of the points of $\mathbb Z^3$ and the centres of its grid cubes. The exact value of $\rho_3$ remains open in these drafts.

### Placing the seven points

Tile the horizontal plane by equilateral triangles of side $a$. Set

```math
h=\frac{2\sqrt{10}-1}{6},\qquad u=h-\frac12,\qquad a^2=12(1-h^2).
```

Mark the triangle centres at height zero, the vertices at both heights $\pm u$ and the edge midpoints at height $h$. Repeat vertically with period $2h$. A horizontal period contains two triangle centres, one vertex and three edge midpoints, counted modulo translations. Thus a spatial period has **seven marks** in volume $`\sqrt3\,a^2h`$. If the construction pierces all cubes, this gives the proposed density $D_\ast$ and hence $\tau_3^\circ(L)\le\lfloor D_\ast L^3\rfloor$ by the finite comparison above.

The draft divides each base triangle into six right triangles by its medians. Five tetrahedra of marked vertices cover the prism over one such triangle between heights zero and $h$. Their edge lengths are at most one. Reflection and translation give the full cover.

The reason short edges suffice is a useful geometric criterion. A closed unit cube whose centre $p$ lies in a tetrahedron of diameter at most one contains a vertex. Choose a random vertex $X$ with probabilities equal to the barycentric coordinates of $p$. Then $\mathbb E X=p$ and $\mathbb E\lVert X-p\rVert^2\le3/8$. If every vertex were outside, assign each one an outward normal $U$ of a violated face. Opposite normals would force two vertices more than one apart. The distinct normals are therefore orthogonal, so $\lVert\mathbb E U\rVert^2\ge1/3$. Cauchy–Schwarz would give the contradiction

```math
\frac14 <
\big(\mathbb E[(X-p)\cdot(U-\mathbb E U)]\big)^2
\le \frac38\left(1-\frac13\right)=\frac14.
```

### Which changes can improve the construction?

**Draft.** Among all piercing sets of the same form with $a,h>0$ and $0<u<h$, the proposed minimum density is $D_\ast$. A second argument addresses more general deformations. Write $S$ for the seven-point periodic set and suppose $f(S)$ still pierces every closed unit cube, with

```math
0.996\lVert p-q\rVert\le\lVert f(p)-f(q)\rVert
\le1.004\lVert p-q\rVert\qquad(p,q\in S).
```

This condition concerns **every pair**. The argument identifies contacts whose lengths must stay at most one and combines them with positive weights.

- If $f(p)=Fp+b_p$ with $F$ linear and the displacements $b_p$ periodic under any finite-index sublattice of the original periods, the draft concludes $\lvert\det F\rvert\le1$. Equality requires a single rigid motion.
- With arbitrary displacements the proposed **lower density** of $f(S)$ is at least $D_\ast$. For a set $A$, this density counts the sparsest translates of large cubes,

  ```math
  \underline D(A)=\liminf_{L\to\infty}\inf_{x\in\mathbb R^3}
  \frac{\#(A\cap(x+[0,L]^3))}{L^3}.
  ```

## Upper bounds in high dimensions

**Drafts.** The two constructions have different advantages. For explicit coordinates in every dimension $d\ge2$, put $m=d+1$ and project $\mathbb Z^m$ onto the hyperplane where the coordinates sum to zero. Sorting the fractional parts of the coordinates produces simplices. Scaling the lattice to control their diameters and enclosing radii gives the proposed bound

```math
\rho_d\le \sqrt m
\left(\max\left\lbrace
\frac{\lfloor m^2/4\rfloor}{m},
\frac{(d-1)(d+2)}{3m}
\right\rbrace\right)^{d/2}.
```

This recovers $2/\sqrt3$ in the plane and 2 in space. In large dimension a probabilistic argument gives a smaller upper bound,

```math
\rho_d\le\big(\tfrac12+o(1)\big)d^2\log d
\qquad(d\to\infty),
```

with natural logarithm. Sample points on a flat torus and use two finite lists of cube centres and rotations. Every unit cube contains a slightly smaller cube from the fine list. Each fine cube is close to a cube on the coarse list. The proof first controls the number of sampled points in the coarse cubes, then estimates how many can be lost in passing to the fine cubes.

## Limits on tetrahedra and layers

**Drafts.** Covering space with tetrahedra of diameter at most one is sufficient for piercing. A set of marks can also pierce by other means. The following bounds constrain specific constructions in three dimensions. In the tiling and triangulation statements every edge has length at most one.

| Construction and hypotheses | Proposed lower bound on density |
| --- | --- |
| A periodic point set containing the vertices of tetrahedra of diameter at most one covering space, with overlaps allowed | $>(6\sqrt2/\pi)(3\arccos(1/3)-\pi)\approx1.488994$ |
| The vertices of a periodic tetrahedral triangulation | $>3/2$ |
| Two distinct translates of one full-rank lattice containing the vertices of a locally finite tetrahedral tiling | $\ge2$ |
| Three such translates, with the tiling face-to-face | $\ge2$ |
| A two-sided stack of parallel planes with all gaps strictly greater than $1/2$, carrying one triangular lattice per plane and piercing all closed unit cubes | Lower density $\ge2.01$ |
| A locally finite stack of slabs, each tiled locally finitely by tetrahedra with vertices only on its two boundary planes | Lower vertex density $\ge9/5$ |

The first bound uses the classical simplex estimate for sphere coverings, discussed by [Coxeter, Few and Rogers](https://doi.org/10.1112/S0025579300002059). The refinement for periodic triangulations counts the integer number of solid angles around each vertex. In the two- and three-translate arguments the tiling itself may be aperiodic. Colouring vertices by their lattice translate constrains the span of the short lattice vectors.

The last two rows impose different conditions on the layers. Each triangular lattice may have its own scale, orientation in the plane and shift. The proposed $2.01$ bound uses tilted test cubes and numerical estimates for the gaps. For the slab bound, the two tilings on either side of a plane may disagree. The proof groups tetrahedra by their apex to estimate the area they cover. The [seven-point construction](#seven-points-per-period) uses closer layers and several translates at some heights.
