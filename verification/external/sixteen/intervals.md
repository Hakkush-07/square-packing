# What a local interval check establishes

Each search concerns one closed unit cube. Its input specifies points the cube must contain, points already in other tiles that it must miss, and any centre inequalities justified by the case. To force a point into the cube, put it on the missed list and exclude every admissible placement. To force at least one point from a set, put the entire set on the missed list in one call. This distinction is used in the six checks on edge 8. [Point lists for edge 8](local/common8.py) · [Inputs by case](common-face.md#the-two-branches)

## Rotations and translations

Changing signs and permuting the axes of a tile preserves its shape. Choose a proper frame that maximizes the absolute scalar component of its unit quaternion among these representatives. Scaling the quaternion to $(1,a,b,c)$, comparison with quarter turns gives $\max(|a|,|b|,|c|)\le\sqrt2-1<0.415$. Comparison with the third turns about body diagonals gives $|a|+|b|+|c|\le1$. Thus eight closed sign boxes suffice, and subdivisions include both sides of each cut. [Quaternion and projection implementation](forced-points/pairtest.cpp) · [Chart and projection inequalities](local/vertex.py)

Write $R$ for the frame, $n_i$ for its columns and $c_0$ for the centre. A prescribed point $p$ satisfies $|n_i\cdot(p-c_0)|\le1/2$ in each of the three directions. A missed point violates at least one of the six signed inequalities strictly. Assign it to a violated face. An upper violation has projection strictly above every prescribed projection, and more than one above every lower violation on the same column. Updates of the permitted offsets, the projected parallelogram test, and the board wall bound $`|(c_0)_j|\le1.5-\sum_i |R_{ji}|/2`$ give further necessary inequalities. The stricter single-face centre bounds in the mixed test require both corresponding shifted marks to be absent. [Earlier wall and projection estimates](../side-three/propagation.md) · [Mixed test](side/mix.cpp) · [Calls using the bounds](side/outgoing.py)

The ordinary programs bound the expressions on integer intervals, generally at scale $10^7$, rounding outward. The two curve checkers seed their square-root calculation with a floating-point estimate, then adjust the integer root until its square and the next integer square bracket the radicand. Each local exclusion succeeds only if every orientation box loses all possible violation assignments. An inconclusive attempt in a driver with several tests leaves its row live. The runner checks each full traversal against its recorded output and compiles the C++ arithmetic with fatal undefined-behavior checks. [Width search](local/width.cpp) · [Integer square-root check](grouped/arc16.cpp) · [Paired-owner driver](two/twocentres.py) · [Replay script](verify.sh)

## Signs near an axial orientation

Use $n_{ij}$ for component $j$ of column $n_i$. If a point difference $v$ must satisfy $n_i\cdot v>t$ for $t=0$ or $1$, with $v_i\le t$ and $n_{ii}\ge0$, its transverse part must have strictly positive dot product with the transverse part of $n_i$. All such transverse vectors must lie in a common open semicircle. A zero vector or incompatible extreme rays exclude the proposed violation assignment. [Cone and width tests](local/width.cpp)

When at least one strict transverse inequality is present and every diagonal entry is at least $1/2$, let $m=\max_{i\ne j}|n_{ij}|$. Then $m>0$. Normalize the off-diagonal entries by $V_{ij}=n_{ij}/m$. For distinct $i,j,k$, column orthogonality gives

```math
n_{jj}V_{ij}=-n_{ii}V_{ji}-n_{jk}V_{ik}.
```

For two prescribed points whose difference satisfies $v_i=1$, use $n_i\cdot v\le1$ and $1-n_{ii}=(n_{ij}^2+n_{ik}^2)/(1+n_{ii})$. This yields

```math
v_j V_{ij}+v_k V_{ik}\le
\frac{n_{ij}V_{ij}+n_{ik}V_{ik}}{1+n_{ii}}.
```

The checker tightens the six normalized intervals with these two inequalities and the strict transverse signs. If all six absolute maxima fall below one, this contradicts the definition of $m$. Other surviving boxes are subdivided. [Implementation for three prescribed points](local/width.cpp) · [Version with further prescribed points](side/mix.cpp)

## Points supplied by two side neighbors

For the nine cases with the two usual side owners, the tests first force the $0.60$ point and then the $0.55$ point in each owner. Consider the harder side in coordinates $(X,Y,Z)=(y,z,x)$ and write $u=X_0-0.5$ for the translated first centre coordinate. If its corresponding mark $W=(0.6,0.6,-0.5)$ is present, the ordinary two-missing-mark bounds do not all apply. The missed opposite midpoint, the wall bound and the chord and disk estimates still give $u\ge-0.1$, $Y_0\ge-0.186$, $u^2+Y_0^2\ge0.207^2$ and $Y_0^2+(0.5-|Z_0|)^2\ge0.393^2$. Only when the $0.60$ point is missed can one additionally use $(u-0.1)^2+(Y_0-0.2)^2\ge0.207^2$ and $(Y_0-0.2)^2+(0.5-|Z_0|)^2\ge0.437^2$. [Original face bounds](midpoints/face16.cpp) · [Four passes](standard/standard_pair.cpp)

Let $B$ consist of the six rectangle vertices with $(X,Y)$ equal to $(0.5,0.5),(0.6,0.5),(0.5,0.6)$ and $Z=\pm0.2$, omitting $(0.5,0.5,0.2)$. Let $J=(0.5,0.52,-0.5)$. Containing $B$ together with the cross-edge implication at the negative end prevents the other side owner from satisfying the two-arrow test. Containing $J$ supplies the implication directly. For a missing $0.60$ probe, passes 0 and 1 use the centre bounds on either side of $Y_0=0.277$ and $0.4$. For a missing $0.55$ probe, passes 2 and 3 prescribe the newly forced $0.60$ point and split at $Y_0=0.4$. Tests 0 and 5 on the neighboring side omit the single unused rectangle point. Test 2 covers the branch with both corresponding shifted marks absent. [Side checker](standard/standard_side.cpp) · [Expected counts by pass](standard/expected.txt)

[The extra patch checks](local/extensions.py) use the two upper edges of the asymmetric convex hull and the ordinary hull with tip $0.524$. They also check the weighted oblique projection and the centre bounds in the paired-mark branch. [Side inputs](local/sides.py) checks the five remaining vertices and the point $J$ in the passes where each is used. It verifies the forced $0.60$ point before using it in the $0.55$ test.

## The central tile in case 19

In the branch with no paired owner, case 19 has a central tile containing the origin and the face centres on $x^-,y^+,z^-$. If its frame is axial, its coordinate intervals already contain, for example, $(-0.5,0.5,0)$, an edge midpoint owned elsewhere. For every other frame write the scaled quaternion as $(1,rt)$, where $\lVert t\rVert_\infty=1$ and $0<r\le\sqrt2-1<27200/65536$. Choose one of six possibilities $t_i=\pm1$. The remaining two coordinates and $r$ vary over closed intervals. [Central checker](side/central19.cpp)

With $d=1+r^2\lVert t\rVert^2$, the numerator of column $i$ has entries $1+r^2(t_i^2-t_j^2-t_k^2)$, $2rt_k+2r^2t_it_j$, and $-2rt_j+2r^2t_it_k$ in cyclic coordinates $i,j,k$. In thousandths, prescribed projection differences are strictly below $1000d$ after the common generic translation. Opposite violations must have a gap exceeding $1000d$. Two missed points whose midpoint is prescribed cannot choose the same violated face. For a required strict sign of $u+r(v+rw)$ with $u=0$, the search divides out $r>0$. If the upper bound on $v$ is zero, the upper bound on $w$ must be positive. This allows closed boxes touching $r=0$ to cover arbitrarily small positive radii. An unresolved terminal box fails the check. [Radial arithmetic and branch conditions](side/central19.cpp)

The central tile must avoid the twelve midpoints, the other three face centres, points on the directed edges and the grouped edge, and points on segments joining marks of other tiles. Forbidding one additional point per run forces the following eleven points into the central tile. All entries are in thousandths of a side unit.

| $z$ | $(x,y)$ |
| --- | --- |
| 500 | $(50,350),(150,250)$ |
| 490 | $(-150,350),(-50,250),(-50,350),(50,150),(50,250),(50,350),(150,50),(150,150),(150,250)$ |

In the frame $(z,-y,x)$ the upper face owner contains the face centre, its edge midpoint and $(0.6,0.2,0.5)$ by the fixed-point rule. Its forbidden list includes the two ordinary corner patches, neighboring arrow rectangles, the deficient group reaching $0.62$, points of the triangle in $D$, and the eleven points above. The search excludes this tile in 23,640 boxes and 890,505 assignment nodes. [Upper-face test](side/upper19.cpp) · [Individual point checks](side/expected.txt)
