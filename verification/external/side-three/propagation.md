# Propagation across a face

The [Lean statement](../../../SquarePacking/CubePacking/Seventeen/Relay.lean) uses four local hypotheses here. Each concerns **one closed unit cube**. The programs rule out combinations of required and forbidden points after the geometric reductions below. Lean proves how to use the hypotheses with [convexity and disjointness](../../../SquarePacking/CubePacking/Seventeen/Bridge.lean). [Centre estimates](centres.py) check the sign and height cases below. [Incidence](incidence.py) reads all seven program arrays, including both alternatives for the far sibling and both second faces in `eff`. The reductions and the arithmetic run outside Lean.

## Coordinates and witnesses

Subtract the container centre. Apply the signs of `cornerAt s v` and read the axes in the order `third i j`, `j`, `i` after `permute s`. Use exact decimals. Write $F=(.5,0,0)$ for the face centre, $E=(.5,.5,0)$ for the midpoint of the chosen edge and $W_\pm=(.6,.6,\pm.5)$ for its two shifted marks. Its endpoints are $U=(.5,.5,.5)$ and $V=(.5,.5,-.5)$. The four [fifth points](../../../SquarePacking/CubePacking/Seventeen/Owners.lean) in Lean's order are

```math
A=(.5,.5,.2),\quad B=(.5,-.5,.2),\quad C=(.5,.2,-.5),\quad D=(.5,-.2,-.5).
```

The first three fields require $E$ and $F$ to be the unique edge midpoint and face centre in the tile. The segment condition in `takesFace` is unused. Other shifted marks may occur. A [corner patch](../../../SquarePacking/CubePacking/SideThree/Marks.lean) has signed coordinates in $[.5,.775]$ with at least one equal to $.5$. Each [wing](../../../SquarePacking/CubePacking/Seventeen/EdgeSegments.lean) runs up to $.2$ along an edge from its midpoint and up to $.1$ outwards along one incident face normal.

[relay.cpp](propagation/relay.cpp) subtracts $F$. Its three arrays give forbidden points in thousandths in that translated frame. Each pass assumes $A,W_+,W_-$ are absent. For `near` and `far` the two patches exclude both shifted marks.

| Field and array | Additional forbidden points in the counterexample | Orientation nodes |
| --- | --- | ---: |
| `near`, `test1` | Patches at $U,V$, wings on the opposite edge through $B$ and the near perpendicular through $U$. The hypothesis to contradict is $A$ absent. | 316,656 |
| `four`, `test2` | $B,C,D$ all absent. This pass handles only $W_-$ absent. | 413,074 |
| `far`, `test3` | Both patches, the opposite wings, $C$ and the convex hull of $A$ with the patch at $U$. The hull includes $A$. | 206,814 |

For `far` the extra hull points have translated coordinates $(r,.5,z)$ with $.2+.3r/.275\le z\le.5$. They lie in the triangle with translated vertices $(0,.5,.2),(0,.5,.5),(.275,.5,.5)$. In particular $(r,z)=(.05,.255),(.1,.31)$ both qualify. No such hull assumption is used in `near`.

**The other branch of `four`.** If $W_-$ is present, [propagateW.cpp](propagation/propagateW.cpp) subtracts $E$ and reverses the third axis. The prescribed points become $0,(0,-.5,0),(.1,.1,.5)$. Entries 1–4 are the images of $A,B,C,D$. Entries 5–18 are eleven other edge midpoints and three other face centres. Entry 19 excludes $W_+$. Entry 20 alternates between $(0,.1,.6)$ and $(.1,0,.6)$, using the existential missing transverse shift at $V$. Both alternatives must be excluded. The two passes together visit 433,768 orientation nodes.

**The two exclusions in `eff`.** For [eff.cpp](propagation/eff.cpp) first reverse the third axis so the vertex `v` is now $V$. Subtract $E$ for the code. In the centred container the second face under test is $(0,0,-.5)$ in mode 0 or $(0,-.5,0)$ in mode 1. Together with $F$ this exhausts the two light marks, so every shifted mark and every other face centre is absent. The wing through $V$ excludes $(.5,.2,-.5)$. Mode 1 also uses $(.6,t,-.5)$ for $t=-.2,0,.2$ and the midpoint $(.25,0,.5)$ of the forbidden segment from $(.5,0,.5)$ to $(0,0,.5)$. The code switches entry 2 to match the new second face, and uses 16 then 20 exclusions. It omits the unused midpoints $(0,-.5,\pm.5)$. The cumulative counts are 13,858 then 82,816 orientation nodes. No centre bounds enter these two tests.

## Why the three relay passes can restrict the centre

Let $(x,y,z)$ be the centre before translation, $Y=|y|$, $Z=|z|$ and $d_i=1-\tfrac12\sum_j |R_{ij}|$ for the orthogonal frame $R$. The walls give $|x|\le.5+d_x$ and similarly for the other axes. The three passes use

```math
0<x-.5\le d_x,\quad -.25<y<.46,\quad Z<.216,\quad
(x-.5)^2+Y^2>.207^2,\quad Y^2+(.5-Z)^2>.393^2.
```

1. **Ordering.** Sort the absolute coordinates as $a\ge b\ge c$ and reflect to their signs. If the face centre on axis one is missing, [the light-mark lemma](../../../SquarePacking/CubePacking/SideThree/Orientation/Cover.lean) supplies a shifted mark for the edge on the first two axes. That edge midpoint cannot be $E$ because both its shifts would be absent. With this midpoint also missing, [the incidence argument](../../../SquarePacking/CubePacking/SideThree/Incidence.lean) forces $a>.5$, $b>.37$, $c>.3$ and both transverse shifts. Indeed, when $b\ge.5$ the box estimate forces $c>.3$. For $b<.5$ the two missed disks give $b^2+c^2>.393^2$ and $(.5-b)^2+c^2>.393^2$. The shift with positive third sign follows from the box or disk as well. But $E$ cannot oppose either large sign since $.5+.37>\sqrt3/2$, or the smallest sign since $.8^2+.37^2>.75$. Thus one of those three shifts is $W_+$ or $W_-$, impossible. Hence $x\ge\max(Y,Z)$.
2. **Small centres.** Assume $x\le.5$. Write $T=x^2+Y^2+Z^2$. Missing the two transverse face centres and the midpoint at $(.5,0,\pm.5)$ with matching sign gives $T>\max(Y,Z)$ and $T>x+Z-.25$ by the inscribed ball. The [unit chord](../../../SquarePacking/CubePacking/Geometry/UnitChord.lean) gives $(.5-x)^2+Y^2>.207^2$. For $y\ge0$, the missing matching shift and $A$ give the last two ball exclusions used by [shifted.py](propagation/shifted.py), with $.2+Z$ an upper bound for $|.2-z|$. The 631-node bisection at scale $10^5$ forces

   ```math
   (x-.25)^2+(.25+Y)^2+(.25+Z)^2\le.25.
   ```

   For $y<0$ use the missed midpoint $(.5,-.5,0)$ instead of assuming a shift with negative second sign. With $m=\max(Y,Z)$ one has $m-2m^2<\min(x^2,(.5-x)^2)\le1/16$. Since $m\le x$, the second bound first gives $m<1/6$, then $m<.074$. For $x\ge.4$ this contradicts the chord bound. For $x<.1$ it improves to $m<.012$. These bounds give the same displayed inequality on $[0,.1)$ and $[.1,.4)$.

   Now $Y,Z<.19$ and the chord bound gives $x<.418$, so the ball contains the origin. The four missed points $(0,\pm.5,0),(.5,0,\pm.5)$ have all pairwise distances at most one. Every joining segment meets the tile, through the origin, $F$, or a midpoint covered by the displayed inequality. Two of the four misses must violate the same intrinsic axis. Opposite violations need distance greater than one and equal violations exclude the entire segment. Thus $x>.5$.
3. **Large centres.** If $Z\ge.5$ and $Y\le.3$, the [rectangle estimate](../../../SquarePacking/CubePacking/Geometry/DiskBounds.lean) gives a missing midpoint. For $Y>.3$ the same estimate or the inner box gives a missing shift when $y\ge0$, and $E$ is too far away when $y<0$. Thus $Z<.5$. For $y<0$, $E$ gives $Y<.367$. Both $(.5-Y)^2+Z^2$ and $Y^2+(.5-Z)^2$ exceed $.393^2$ by the disk bound. Their minimum is at most $Y^2+(.5-Y)^2$, forcing $Y<.186$. For $y\ge.6$ the [shifted chord](../../../SquarePacking/CubePacking/SideThree/Shifted.lean) hits $W_\pm$. For $.46\le y\le.6$ use the $.207$ chord when $x\le.7$ and the $.437$ disk when $Z\ge.13$. The remaining case needs the stronger chord check below.
4. **Final bounds.** For $y\ge0$ the two missed disks give $Y^2+(.5-Z)^2>.393^2$ and $(.6-Y)^2+(.5-Z)^2>.437^2$. If $Z\ge.216$, they force $Y>.271$ and $Y<.269$. For $y<0$ the first inequality and $Y<.186$ suffice. The last chord and disk exclusions now follow from the missed midpoints $(.5,0,\pm.5)$.

### The stronger chord check

For $t=x-.5\in[.2,d_x]$, $.46\le y\le.6$, $Z\le.13$, a face-or-shift conclusion is insufficient because $F$ is already present. In [check.cpp](propagation/check.cpp) the `j == 46` interval requires the **chord alone**. With rows $X,Y',Z'$ of the frame and distinct columns $i,j,k$, it checks

```math
|Y'_i(t-.1)+X_i(.6-y)|\le (|Z'_j|+|Z'_k|)/2-|Z'_j Z'_k|.
```

The point at centre height belongs to the inscribed ball since $.4^2+.14^2<.25$. The [signed two-miss bound](../../../SquarePacking/CubePacking/Geometry/Sections.lean) would strictly reverse one inequality if both shifts were absent. For the shortcut $`|Z'_i|\ge.996`$, put $`s=\sqrt{1-(Z'_i)^2}<.09`$. The left side is at most $s\sqrt{.4^2+.14^2}$ and the right side at least $(s-s^2)/2$. The checker orders the first row, uses two half-angle parameters in $[0,.5]$ and one in $[0,1]$ with independent sine and cosine signs, and bounds the bilinear right side at rectangle corners. Its other $y$ intervals are redundant here.

## Reading the three violated-face searches

The programs `relay.cpp`, `propagateW.cpp` and `eff.cpp` instead sign and order columns so the **second** row is decreasing and nonnegative. The first element is at least $1/\sqrt3$. The half-angle parameters for this entry, the transverse basis and the remaining ordered pair lie in $[0,.52],[0,1],[0,.415]$ respectively. Eight sign choices include both orientations. The [shared orientation formulas](common/search.hpp) also cover an axial row. In that case the two remaining rows range over the orthogonal frames of its perpendicular plane. The intervals use integer scale $10^7$, closed splits and outward rounding. The separate `check.cpp` uses $10^8$.

For translated centre $p$ and column $R_i$ set $a_i=.5-R_i\cdot p$. Each prescribed point $q$ requires $0\le a_i+R_i\cdot q\le1$ on every axis. Each forbidden point must strictly violate one of the six bounds. The search branches on a possible violation and keeps the relaxed endpoint in its interval. Points at distance at most one cannot violate opposite faces on the same axis. A surviving full assignment triggers further orientation subdivision. An unresolved box must fail the run.

Only `propagateW.cpp` tightens both ways between centre coordinates and intrinsic coordinates twice per node. In its translated frame the circumradius and walls give
$-.7661\le p_x\le d_x$, $-.7661\le p_y\le\min(.3661,d_y)$ and $-.3661\le p_z\le\min(.8661,.5+d_z)$. Check the denominator sign when solving a row with coefficient magnitude at least $10^{-5}$ and the one-unit outward allowance after integer division.

Both relay searches also test a violated normal with first component $-b<-.9$ for points with $q_x\ge0$. If the transverse displacement belongs to the parallelogram spanned by the other two projected columns with coefficients in $[-.5,.5]$, the wall bound limits the violation to $b(1-b/2)\le.5$. Thus one absolute transverse determinant must exceed $b/2$. This test also applies to midpoints of two points assigned to that same face, since strict violation persists along the segment. Review the point lists, interval bounds and skipped cases together. Matching subdivision counts alone cannot justify a geometric exclusion.
