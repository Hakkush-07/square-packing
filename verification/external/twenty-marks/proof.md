# The ordinary twenty-mark argument

Work in $B=[-3/2,3/2]^3$ and put $K=[-1/2,1/2]^3$. Marks and tiles include their boundaries. The lower bound constructs a missed tile for any proposed set of 19 marks. The upper bound verifies one explicit set of 20. [Coordinates](../../../results/unavoidable-sets.md#twenty-marks-at-side-three) · [Replay and outputs](README.md)

## Checked reduction for both families

For the lower bound it suffices to exhibit a missed cube with a coordinate-parallel edge. [Lean](../../../SquarePacking/Piercing/SideThree/Twenty/Profiles.lean) records the position of each centred coordinate in one of seven classes, using the three cuts $-1/2,0,1/2$ and a separate class for equality at each cut. A single $0<\varepsilon\le .01$ separates every unequal coordinate from its cut. Signed permutations commute with this encoding.

[The twelve tests](reduction.py) combine six planar squares with two axial interval centres, $1$ and $\varepsilon/2$. The tiny rotations use half-angle tangent $\varepsilon/200$. For the near-diagonal square use cosine and sine $21/29,20/29$ and centre $(0,1/4)$. This rational choice suffices for the finite proof. Each test fits for every allowed gap. If the test hits a mark, its cell must be in the corresponding list. [The export comparison](README.md#replay) checks all $343\times12$ entries against Lean.

[The cell search](cells.py) first rules out any six planar marks by branching on an unhit test and every still available site that can hit it. It then checks the corner and missing-edge restrictions on the whole cell set. [Enumeration](axes.py) distributes all 19 marks, including repeats, over corners, edges, faces and the interior. It considers every subset of the twelve edges as a possible set of empty edges. After the slab bounds 81,144 distributions remain. The compatible labels leave 744 one-face cases and 252 two-face cases. For every one-face case the same unhit-test search excludes all choices of cells, including the last twelve cases of the older argument. Every two-face case satisfies the pattern used by [the escaping rotation](../../../SquarePacking/Piercing/SideThree/Twenty/Escape.lean). Both the test cubes and this escape have an axial edge.

The upper proof handles arbitrary orientations and therefore also the restricted family. The following sections give the earlier planar and unrestricted derivations and the geometric details of the upper bound.

## Why nineteen marks fail

Classify marks by how many absolute coordinates are at least $1/2$. Call the four counts $P,A,B_2,C$. A mark of type $A$ belongs to one signed outer slab, a $B_2$ mark to the intersection corresponding to one edge of $K$, and a $C$ mark to one corner cube. The eight disjoint corner cubes each need a mark. Each of the six outer slabs needs at least seven, since a planar unit square in its projection times the slab interval is a unit cube.

Here is the planar seven-mark bound. Six marks in the side-three square would need at least four in its disjoint corner squares. On each of the four sides of the central square, test the two endpoint choices of the biased tilt below, each with weight $1/2$. A corner mark contributes at most $1/2$ across the four sides and each other mark at most one. Equality forces four corner marks strictly outside the central square and two other marks on its sides. Small translations force the latter onto opposite open sides, say $(\pm.5,v_\pm)$. The two diamonds $|x|+|y\pm.25|\le1/\sqrt2$ miss the corner marks and require opposite strict signs for $v_+,v_-$. A small rotation about the centre then sends both remaining marks outside the square.

### The geometric tests for labels

Choose $0<d<.5$ so close to $.5$ that $x-1+d>0$ for every mark-coordinate magnitude $x>.5$. This is possible because there are finitely many marks. In the $xz$ plane set $c=\sqrt{1-t^2}$, $a=1.5-(c+t)/2$. Rotate the central unit square by the matrix with rows $(c,t),(-t,c)$ and translate by $(a,-dt)$. The outer $x$ wall is flush. At $z=\pm .5$ the second inverse coordinate is $z+(x-1+d)t+O(t^2)$. At $x=z=.5$ the first one is $-.5-dt^2+O(t^3)$. For sufficiently small $t>0$ the only surviving longitudinal endpoint has $x>.5,z=-.5$. Reflection selects the other endpoint.

- **Missing edge.** Multiply the biased square by the interval $[.5,1.5]$ in $y$. If the edge carries no $B_2$ mark, a hit for the selected endpoint must come from its corner. Test both transverse directions. At the vertex either a single corner mark has equality only along the missing edge (label $W_e$), or two marks are needed, each strictly above $.5$ along a different incident face normal and equal to $.5$ along the remaining axes (labels $U_j,U_k$). If the vertex meets $d_v$ missing edges this requires at least $\max(1,d_v)$ corner marks.
- **Empty face.** A $B_2$ mark on an edge of face $j$ is eligible for that face if its other transverse magnitude equals $.5$. It is strictly eligible if its normal magnitude also exceeds $.5$. When face $j$ carries no $A$ mark, use the biased square times $[-.5+t,.5+t]$ in the other direction. At each vertex, for either ordering $(e,f)$ of the two edges of that face, a hit needs a $U_j$, an eligible mark on $e$, or a strictly eligible mark on $f$. Trying both orderings preserves the distinction between touching and strict eligibility.

The enumerations distribute $P+A+B_2+C=19$ marks, allow repeated sites, impose the six slab counts, then match the edge labels at their two endpoints. A singly occupied edge can receive one strict label or a shared label. A multiply occupied edge can be granted both strict labels. Granting extra labels to an ineligible mark can only enlarge the set of survivors.

### Two enumerations and the last rotation

With unrestricted test cubes there are two more necessary counts, $2P+A\ge2$ and $2B_2+C\ge24$. For the first, rotate $K$ slightly about a body diagonal in either sense. Translate by a small sign vector of order $t^{3/2}$, excluding the two signs parallel to that diagonal. Face marks cover at most half the choices. The open edges and vertices miss all choices. For the second, average the twelve tilted edge tests. A $B_2$ mark can serve at most one edge, and a corner mark at most half an edge in total. [Moving-cube boundary estimates](../../../papers/fractional-piercing-at-side-three.pdf)

The first enumeration uses symmetry on the placements of one or two face marks. Of 4,747 layouts passing the slab count, three survive. The second tries all signed faces and supplies each corner mark’s possible labels individually. Of 8,620 layouts, 36 survive with 252 compatible labellings. Every survivor has $(P,A,B_2,C)=(0,2,9,8)$. Send the two face marks to the negative $x$ and $y$ slabs. Number vertices by bits of weights $1,2,4$ for positive $x,y,z$. The missing edges are $\lbrace 01,26,45\rbrace$, $\lbrace 02,15,46\rbrace$ or $\lbrace 04,15,26\rbrace$. Only edges $04$ and $37$ can carry shared marks. Except possibly at $3,7$, each corner mark must be a $W_e$ and lies outside $K$. [First enumeration](counts.py) · [Independent enumeration](independent.py)

It follows that every mark inside $K$ satisfies one of three conditions.

```math
y=-.5,\qquad x=-.5\;\text{and}\;y<.5,\qquad x=y=.5 .
```

Choose $\delta<.5$ above every mark coordinate $y<.5$. Rotate $K$ about $z$ by a small positive angle $\theta$ and translate its centre by $(\delta\sin\theta,2\sin\theta,0)$ in the rotating frame. For $t=\tan(\theta/2)$ and $s=\sin\theta$ the first two inverse coordinates are exactly

```math
x'=x+s(y-\delta-tx),\qquad y'=y-s(x+2+ty).
```

In the three cases respectively $y'<-.5$, $x'<-.5$, and $x'>.5$ for all sufficiently small $t>0$. Marks outside the limiting closed cube stay outside. There are finitely many marks, so one contained cube misses them all. Lean proves this motion for an arbitrary finite set satisfying the three displayed conditions. [Lean rotation proof](../../../SquarePacking/Piercing/SideThree/Twenty/Escape.lean)

### Requiring a coordinate-parallel edge

The body-diagonal centre test may use a cube outside this restricted family. The axial enumeration instead uses the biased tests, corner cubes and slab counts. Between one and seven edges can be missing because $B_2\le11$ and $19\ge C+B_2\ge 2|M|+12-|M|$ for the set $M$ of missing edges. The 81,144 layouts surviving the slab tests give the two-face layouts above and 36 additional one-face layouts with 744 labellings. The two-face rotation keeps its $z$ edge parallel. [Axial enumeration](axes.py)

Put the single face mark $a$ on the negative $x$ side. All other marks inside $K$ lie on the edges of its positive $x$ face. Small rotations about $z$ with translations $(\delta t,2t,\pm t)$, where $a_y<\delta<.5$, force a mark in the relative interior of each edge $z=\pm.5$ on that face. Interchanging $y,z$ forces the other two edges. Only 12 labellings allow all four. Up to exchanging $y,z$, the missing edges are $x=-.5,z=\pm.5$, and marks on edges parallel to $x$ have $|z|>.5,|y|=.5$.

In the slab $-.5+\varepsilon\le z\le.5+\varepsilon$, with $\varepsilon>0$ small, all marks have $|x|\ge.5$. Only $a$ and the mark $b$ on $x=z=.5$ can have $|y|<.5$. The two planar diamonds above require $a_y,b_y$ of opposite strict signs. Rotate the central square through a small angle with $\theta b_y>0$. Its first inverse coordinate is $x+\theta y+O(\theta^2)$, sending $a$ left and $b$ right. All four vertices of the central square leave under a small nonzero rotation. Taking the product with the slab interval gives the missed cube.

## Covering cubes with a coordinate-parallel edge

Fix the axial direction. At every mark’s axial coordinate plus or minus $.5$, the set of marks in the moving closed unit slab can change. At a cut point the slab retains all marks from an adjacent open interval. Project the active marks into the transverse plane and discard supersets. Two minimal projections per axis remain, of sizes 7 and 8 for $x$, 8 and 10 for $y$, and 7 and 9 for $z$.

Test both reflected angular ranges for each projection. In thousandths let $c=\cos\theta,s=\sin\theta$ with $0\le\theta\le\pi/4$. A square with intrinsic centre coordinates $(A,B)$ must satisfy $|cA-sB|,|sA+cB|\le1500-500(c+s)$. A missed mark must be strictly beyond at least one of four faces. Substitute $u=\tan(\theta/2)\in[0,83/200]$ and clear positive denominators. Sign tests on degree-four Bernstein coefficients exclude individual faces or incompatible pairs throughout each angular interval. Exhausting the 12 planar tests takes 30 leaves. This supplies the cover for all three choices of parallel axis. [Exact planar check](parallel.py)

## Covering freely rotated cubes

Let $R$ be the orientation matrix and $d_i=1-\frac12\sum_j|R_{ij}|$. The wall constraints on the centre $u$ are $|u_i|\le.5+d_i$. Reflection of the mark set allows $u_y,u_z\ge0$. The centre checker uses the inscribed ball, inner boxes, disks and unit chords through marked pairs. Subdivision ends with 1,364 centre boxes. Each passes one of these tests, lies in the two-chord strip, or lies in one of the five regions in the input table. [Geometric inequalities](geometry.md) · [Centre checker](centers.py) · [Regions in thousandths](inputs.txt)

For each remaining region permute or reflect its near wall to the first coordinate and subtract $.5$ from that coordinate for both the marks and centre. For instance $C_1$ uses $(y-.5,x,z)$ and $A$ uses $(-x-.5,y,z)$. Order and sign the intrinsic axes so that the first row of $R$ is nonnegative and decreasing. Write the three rows as

```math
X=(c,sU,sV),\quad Y=(sA,-cAU-eBV,-cAV+eBU),\quad
Z=(sB,-cBU+eAV,-cBV-eAU).
```

Here each of $(c,s),(|A|,|B|),(U,V)$ is on the first-quadrant unit circle, $U\ge V$, and $e=\pm1$. At $s=0$ take $U=1,V=0$. The half-angle ranges $[0,.52]$, $[0,1]$, $[0,.415]$ cover these possibilities since $c\ge1/\sqrt3$. The search tries both signs for $A,B,e$.

Put $b=R^{\mathsf T}u$. A mark $p$ outside the closed cube must have some signed violation $b_i-R_{\bullet i}\cdot p>1/2$ or $b_i-R_{\bullet i}\cdot p<-1/2$. Assign one violated face to each mark being tested. The checker tightens intervals using $u=Rb$, $b=R^{\mathsf T}u$, the walls, and the inscribed ball. Two marks at distance at most one cannot violate opposite faces along one intrinsic axis. Testing a subset of marks suffices to contradict avoidance.

Two further tests handle positive violations with $p_1\ge0$ (here $p_1$ denotes the first world coordinate). For the first column, substituting $u_1\le d_1$ into the violation forces $A(u_2-p_2)+B(u_3-p_3)-c(U+V)/2>0$. For a column $i$ with $X_i>0$, the transverse displacement must lie outside the parallelogram spanned by the other two column projections with coefficients in $[-.5,.5]$. Otherwise subtract their combination from $u-p$. Its scalar product with column $i$ would be at most $X_i(d_1+\tfrac12\sum_{j\ne i}X_j)=X_i(1-X_i/2)\le.5$. The determinant test for that parallelogram can also be applied to the midpoint of two marks assigned the same positive violation.

If some full assignment still looks possible, bisect an angular parameter and check both halves. Outward rounding uses integers at scale $10^7$. An empty branch or a mark with no possible violated face closes the branch. An indivisible interval or the depth limit with a surviving assignment raises an error. All five regions close. [The shared frame checks](../side-three/frames.py) verify the change of basis, half-angle ranges and projection inequalities used in these tests. [Five orientation searches](rotations.cpp) · [Counts by region](README.md#replay)
