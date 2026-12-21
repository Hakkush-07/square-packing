# Assigning an edge to a corner or a face

[Lean](../../../SquarePacking/CubePacking/Seventeen/Vertices.lean) derives [RoleGeometry.assign](../../../SquarePacking/CubePacking/Seventeen/Roles.lean#L17) from the face alternative, shifted mark, corner probes and six rectangle vertices. The [centre](centres.py), [corner](corners.py) and [point-list](incidence.py) checks accompany the six searches below. The local numerical exclusions are external inputs.

## What the witness must contain

Subtract the container centre and use signed coordinate permutations. The tile contains exactly one edge midpoint $E=(.5,.5,0)$, at least one shifted mark and at most one face centre. At neither endpoint does it own the whole triple

```math
W_x^\pm=(.5,.6,\pm.6),\qquad W_y^\pm=(.6,.5,\pm.6),\qquad W_z^\pm=(.6,.6,\pm.5).
```

All decimals are exact. Write $(x,y,z)$ for the tile centre. The [role definitions](../../../SquarePacking/CubePacking/Seventeen/Owners.lean#L17) require one of these witnesses.

* **Face.** After possibly exchanging $x,y$, the only face centre is $F_x=(.5,0,0)$. The tile must meet at least one [segment](../../../SquarePacking/CubePacking/Seventeen/EdgeSegments.lean#L21) of the form $(.5,t,\pm.5)$ with $|t|\le.175$ or $(.6,t,\pm.5)$ with $|t|\le.186$. Reversing the edge exchanges its ends and preserves this union.
* **Corner.** Reflect $z$ to choose $W_z^+$ in the tile. Require $|z|\le.5$ and both rectangles obtained by extending the edge segment $(.5,.5,t)$, $|t|\le.2$, outwards by $.1$ along each transverse axis separately. The six vertices include both required fifths. Either $x,y\ge.4$, or disjointness from the opposite patch must force **all four** points $(.5+r,.5,.5),(.5,.5+r,.5)$ for $r=.02,.08$. The square $[.5,.775]^2\times\lbrace -.5\rbrace$ is part of that patch.

The [case split in Lean](../../../SquarePacking/CubePacking/Seventeen/Roles.lean#L141) already handles complete triples, multiple face centres and no shifted mark. The hypothesis allows arbitrarily many additional shifted marks. The smaller [one-light-mark result](../../../SquarePacking/CubePacking/Seventeen/EdgeSegments.lean#L68) alone cannot supply these rectangles.

## Locating the edge

First sort the absolute centre coordinates $x\ge y\ge z\ge0$, before fixing the edge label. Write $d_i=1-\tfrac12\sum_j|R_{ij}|$ for the margin of row $i$ of the orthogonal frame. Containment gives $|x_i|\le.5+d_i$. The [box and disk estimates](../../../SquarePacking/CubePacking/Geometry/DiskBounds.lean) enter the following reduction.

* If $x\le.4$ or $y\le.277$, the face centre $F_x$ is present. Indeed for $x\le.5$ its absence would give $z^2>x(1-x)-y^2\ge y-2y^2$ by the inscribed ball, hence $y>1/3$. If $x\le.4$ this forces $z^2>.08$, putting the triple and $E$ inside the ball. For $x\ge.5,y\le.277$ use the disk of radius $.393$. The edge lies on this face by [Ordered.central](../../../SquarePacking/CubePacking/SideThree/Central.lean#L97) when $x\le.5$, since four missed midpoints would force several face centres. For $x\ge.5$ use the [four-point argument](../../../SquarePacking/CubePacking/Geometry/FourPoints.lean#L142) if $y+z\le.5$, and the disk at $E$ otherwise.
* For $x>.4,y>.277$, the edge is $E$ and $z<.5$. When $x\le.5$, the ball contains $E$ since $x+y>.5$ and $z\le y$. When $x\ge.5>y$, missing $E$ gives $(.5-y)^2+z^2>.393^2$, hence $y>.37,z>.3$. The disk then gives the positive triple. For $y\ge.5$ the box gives either $E$ when $z\le.3$ or the triple otherwise. In both triple cases the unique edge can have no negative sign by the circumradius bound $.8^2+.37^2>.75$. This would be a complete endpoint, contrary to hypothesis. Finally, if $F_x$ is absent, [Ordered.light_hit](../../../SquarePacking/CubePacking/SideThree/Orientation/Cover.lean#L120) gives one of $W_z^\pm$.

## Exactly one face centre

Use the following three tests. Each unit chord at centre height reaches height $.5$ or $-.5$ because the centre height belongs to $[-.5,.5]$.

1. Exchange the last two axes as needed so the midpoint is $(.5,\pm.5,0)$. For $x\le.4$, [innerFW.py](assignment/innerFW.py) uses $T=x^2+y^2+z^2>\max(y,z,x+z-.25)$ from missed marks. Either the line through $(.5,\min(y,.175))$ lies within $.207$ of the centre in projection, or $(x-.25)^2+(.25+y)^2+(.25+z)^2\le.25$. In the latter case $T\le.25$ by expansion if $y+z\ge.025$, and directly otherwise. Apply [four_misses_impossible](../../../SquarePacking/CubePacking/SideThree/Central.lean#L52) with $t=.5$ to $(0,\pm.5,0),(.5,0,\pm.5)$. The two opposite joins contain the origin and $F_x$, and the four mixed midpoints belong to the ball.
2. For $x\ge.4$ and both other coordinates at most $.277$, use the same line if $x\le.5$. Otherwise use $(.6,\min(y,.186))$. Its offsets satisfy $|u|\le\max(.1,d_1-.1)$ and $|v|\le.091$. For $|u|\le.1$ use [chord_hits_207](../../../SquarePacking/CubePacking/Geometry/UnitChord.lean#L96). Otherwise apply [Good.narrow and chord](../../../SquarePacking/CubePacking/Seventeen/FaceTest/Basic.lean#L33) with [good](../../../SquarePacking/CubePacking/Seventeen/FaceTest/Normal.lean#L92) at every column. The disk estimate gives the centre-height point.
3. In the remaining range $x>.4,y>.277$ with $F_x$ present, first allow a face witness. Failing that, for $y\le.6$ take $u=x-.6$, $v=y-.186\in[0,.414]$. The two lines at offsets $v,v-.414$ have centre-height points by the ball or disk estimate. If every column is safe on the second line, the unit chord gives a shift. Otherwise [Good.both](../../../SquarePacking/CubePacking/Seventeen/FaceTest/Basic.lean#L42) gives a face witness on the first. For $y\ge.6$ use the [shifted chord](../../../SquarePacking/CubePacking/SideThree/Shifted.lean#L58). These applications avoid separate numerical width checks.

Reflect to $W_z^+$ and translate by $E$. [mixed.cpp](assignment/mixed.cpp) uses $u=x-.5\ge-.1$, $v=y-.5\ge-.223$, $u\ge v$, $|z|\le\min(.5,.5+v)$ and $|z|\le.3$ when $u,v\ge0$. Check the latter restriction from the triple exclusion. Negative $x,y$ faces are too far away by the circumradius. The mode loop prescribes $F_x,F_y,F_z^+,F_z^-$ respectively, and branches on **one** missing sibling of $W_z^+$.

| Tests | What an exclusion supplies |
| --- | --- |
| 0–5 in each mode | The six rectangle vertices, one missed vertex at a time. Convexity supplies both rectangles. |
| −1 in modes 1–3 | Excludes $y\le.4$. The duplicate missed point adds no premise. |
| 6–9 in mode 0 | For $y\le.4$ and a missed opposite patch, rules out missing each probe. The last five points of the array lie on that patch. |

Mode 0 assumes the face test failed. Its four missed endpoints project to $(.5,.175),(.6,.186)$, each farther than $.207$ from the projected centre by the unit chord. For $x\ge.5$ they also give disk exclusions of radii $.393,.437$ respectively. Modes 1–3 use the missed ball at $F_x$ and, for $x\ge.5$, missed disks of radius $.393$ at $F_x$ and $(.5,0,\pm.5)$.

## No face centre

The edge argument gives $x,y>0$, $|z|<.5$ and some $W_z^\pm$. We can now exchange $x,y$ and reflect $z$ independently.

* [transverse.cpp](assignment/transverse.cpp) supports $x,y>.37$ and, if either is at most $.4$, a hit at height $+.5$ or $-.5$ over each of $(.5,.5),(.6,.5),(.5,.6)$. A missed opposite patch removes the lower choices, so interpolation gives all four probes. The [Lean split proof](../../../SquarePacking/CubePacking/SideThree/Transverse.lean#L150) assumes both sibling shifts are missed. The present reduction must use only the absence of other edge midpoints and face centres.
* For the three vertices at height $-.2$, arrange a miss of $W_y^+$ by exchanging axes. If $W_z^+$ is present, incompleteness suffices. Otherwise [fork.cpp](assignment/fork.cpp) excludes simultaneous ownership of $W_x^+,W_y^+,W_z^-$. Its special normal test follows by comparing the missed $W_z^+$ with those three hits. The outward normal obeys $\min(n_x,n_y)>n_z>0$.
* [shield.cpp](assignment/shield.cpp) supports a chord of length $.8$ through centre height over $(.6,.5)$. The missed $W_y^+$ then forces the lower vertex when $z\ge-.2$.
* For $V=(.5,.5,-.2)$ the [middle vertex lemma](../../../SquarePacking/CubePacking/Seventeen/EdgeSegments/Wing.lean#L60) gives either $V$ or $W_y^+$. Apply it with $u=y-.5$, $v=x-.5$ and $t=z+.2$ after exchanging the first two rows. The bounds $x,y>.37$ and the two walls give $|u|\le d_2$ and $-.13\le v\le d_1$. The height range is $-.3\le t\le.7$. Lean proves this whole implication in local coordinates.
* For $t\le.3$ or $t\ge.5$ the box and disk estimates suffice. Otherwise, when $x\le.5$, align the last axis with $(.1,0,.8)$. The transverse offset is at most $(.5\cdot.1+.8\cdot.13)/\sqrt{.65}<.2$, allowing a chord of length $.828>\sqrt{.65}$. For $x\ge.5$, a miss of $V$ yields $V+(.275,0,.775)$ by the oblique bound and $V+(0,0,57/70)$ by the vertical chord. Their combination with weights $4/11,7/11$ is exactly $W_y^+$.
* For the last vertex $(.5,.6,-.2)$, a simultaneous miss with $W_y^+$ would violate two distinct facets since their distance is $\sqrt{.66}<1$ and the centre-height points are inside. [junction.cpp](assignment/junction.cpp) checks the opposite-sign case of the resulting inequality. Equal signs and the limiting case below require analytic estimates. For $z\le-.2$ check both outer vertices directly by the box or disk bounds. Repeat the argument after reflecting $z$, allowing a fresh exchange of horizontal axes.

## What to audit in the arithmetic

The C++ searches bisect closed boxes in half-angle variables $t$, using $((1-t^2)/(1+t^2),2t/(1+t^2))$ and outward rounding. The Python centre test uses integer endpoints at scale $10^5$. The [expected counts](assignment/expected.txt) distinguish the six runs and the four cumulative mixed modes.

**Fork and mixed.** Both use the [shared search](common/search.hpp) at scale $10^7$ and point coordinates in thousandths relative to $E$. Order and sign intrinsic columns so row $Y=(c,sU,sV)$ is decreasing and nonnegative. The half-angle ranges $[0,.52]$, $[0,1]$, $[0,.415]$ cover $c\ge1/\sqrt3$, the free rotation and $U\ge V$, with all eight sign choices. For centre $C$ and column $R_i$, put $a_i=.5-R_i\cdot C$. A required point $p$ imposes $0\le a_i+R_i\cdot p\le1$ in every column. Each miss must violate one bound strictly. Points at distance at most one cannot violate opposite bounds of the same column. A surviving assignment triggers subdivision.

Mixed also refines $C=R(.5-a)$ twice. If the same face with outward $n_x=-B<-.9$ excludes two points with nonnegative first coordinate, their midpoint violates it too. The transverse projection of each must lie outside the parallelogram generated by the two remaining columns. Otherwise the first-coordinate wall bound would give $n\cdot(p-C)\le B(1-B/2)\le.5$. The determinant of this parallelogram has magnitude $B$, giving the threshold $B/2$.

**Transverse and shield.** At scale $2^{26}$ both use a vertical row $Z\ge0$ and horizontal rows $P,Q$. A centre-height hit and $2|Q_i l-P_i m|\le Z_j+Z_k-2LZ_jZ_k$ for all three choices of unused column $i$ suffice for a chord of length $L$ at offset $(l,m)$. Write $|P_i|=sA$, $|Q_i|=sB$, $Z=(c,sX,sY)$ in the order $i,j,k$, and $D=2d_2$. The tests use $G_L=X+Y-2LsXY-AD$.

* If $x\le.4$, the ordering argument above forces $y>.5$. A half-unit chord through centre height over $(0,.5)$ would hit a forbidden point. Thus $v=y-.5>.2$, since otherwise $2\sqrt{x^2+v^2}<\sqrt2-.5$ suffices by Cauchy–Schwarz. For $P_iQ_i\ge0$ the half-chord test follows from $2|Q_i x-P_i v|\le\max(.8|Q_i|,D|P_i|)$, using concavity in $X+Y$ and the [margin bound](../../../SquarePacking/CubePacking/Geometry/MatrixBounds.lean#L159). This also covers the omitted first column in the shield fallback.
* In transverse, a failed centre-height test requires equal signs (mode 1). A short chord with its centre-height point present requires opposite signs (mode 0). The disk rules out a centre miss for $x\le.37$, and $G_{.5}\ge.74B$ rules out a short chord there. For $.37\le x\le.4$ the code tests the three desired chords at the endpoints of the $x,v$ intervals. Its mode 0 fallback compares upper and lower endpoints at $(.6,.5)$ and $(0,.5)$ in both orders. Each difference is at least $.5$ even for a repeated column since $.6|P_i|+.5Z_i\le1$. The second chord misses height zero, forcing the first to meet one required height.
* Mode 0 skips $B\le.001$. For $Y\le4B$, expand $G_{.5}$ as in the code to get $G_{.5}\ge-2Y^2+AB[s+(1-s)cX]$. Use $X,A>.999$ and $s+(1-s)c\ge23/27$. Otherwise use $G_{.5}\ge.65XY+AB[s+c(Y-X)]$, splitting at $X=4B$. Both give $.8B$. Shield uses $G_{.8}\ge.46B$ or $.4B$ for $x\ge.4$ when the ordinary margin bound fails. Its fallback excludes $x<.4$ again by the forbidden half-unit chord.

**Junction.** With two positive vertical components $sU,sV$ and unused component $c$, eliminating height gives the necessary strict inequality

```math
(U+V)/2-.8sUV < p(x-.5)+q(y-.5)+.1[e(p+q)cUV-pV^2-qU^2],
```

where $p^2+q^2=U^2+V^2=c^2+s^2=1$ and $e=\pm1$. The horizontal rows in column order unused, upper, lower are $(-esq,ecqU-pV,ecqV+pU)$ and $(esp,-ecpU-qV,-ecpV+qU)$. Let $M$ denote the left side and $C$ the bracket.

* For nonpositive $p,q$, bound the right side by $\sqrt{.0698}+.05\sqrt2 c$ and $M$ below by $\min(.5,1/\sqrt2-.4s)$, splitting at $c=.6$. For nonnegative $p,q$, the margin bound suffices unless $C>0$. In that case use $C\le\sqrt2 c(U+V-p-q)$ and the weighted row norm bound $p\lVert R_1\rVert_1+q\lVert R_2\rVert_1\ge U+V+2spq$. Check the resulting inequality by splitting at $pq=.8UV$ and using $U+V-p-q\ge2(\sqrt2-1)UV-pq$.
* For opposite signs take $p=-P,q=Q$ with $P,Q\ge0$, $h=\min(U,V)$ and $r=\max(U,V)$. Use $C\le Pr^2-Qh^2+c|P-Q|rh$ and $\lVert R_2\rVert_1\ge sP+Qr+\min(cPh+|cPr-Qh|,cP(r-h)+Qh)$. The code bounds twice the difference at scale $10^7$. It skips $P,h\le.004$. There the proposed bound is $(1-1.6s-.2c)h+(s-.46)P+|h-cP|-4(h^2+P^2)$. The separate line check treats $h=cP$, giving a lower bound $.02(h+P)$ for the piecewise linear part together with the two axis checks.

[The sign checks](corners.py) handle the omitted ranges with rational bounds. For example, for $h,P\le .004$ they use $1-r\le h^2$ and $1-Q\le P^2$ to keep the discarded terms below $4(h^2+P^2)$. The separate line check and the two axes pay $.02(h+P)$, which suffices including at the origin. [The view check](incidence.py) verifies the labelling of the six vertices and the four probes in the mixed tests.
