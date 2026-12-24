# The extra point forced by the opposite corner

[FiveGeometry.cross](../../../SquarePacking/CubePacking/Seventeen/Relay.lean#L79) concerns one edge tile. The [corner extension](../../../SquarePacking/CubePacking/Seventeen/Extend.lean#L42) is proved separately in Lean. Here disjointness from the extended patch is already a premise. This explains why the numerical check for this implication needs only [edgefull.cpp](cross/edgefull.cpp).

## Local coordinates

Lean [checks the coordinate change](../../../SquarePacking/CubePacking/Seventeen/Cross.lean#L50). Use the signed coordinates of the [motion argument](motion.md), reading the axes in the order $j$, $\mathrm{third}(i,j)$, $i$ and translating the edge midpoint to zero. Write $X,Y,Z$ for the rows of the frame, $d_L=1-\sum_f|L_f|/2$ for a row margin, and $(u,v,z)$ for the centre. The [corner test](../../../SquarePacking/CubePacking/Seventeen/Owners.lean#L33) in the definition of the tip bounds $|z|\le0.5$. The large transverse coordinates and outer walls give $-0.1\le u\le d_X$ and $-0.1\le v\le d_Y$. The shifted mark $(0.1,0.1,0.5)$ belongs to the cube. The cube misses

```math
\mathrm{conv}\big([0,0.275]^2\cup\lbrace(0.528,0)\rbrace\big)\times\lbrace-0.5\rbrace.
```

The square belongs to the opposite patch, and the extra point is the probe at distance $66/125$. The required point is $U=(0,0.02,0.5)$. Suppose it is missed. All decimals below are exact.

## The interval check

Sign and order the columns so $Z_0\ge Z_1\ge Z_2\ge0$. For $Z_1\ge0.05$ the [shared subdivision](common/vertical.hpp) covers the same parameter box and eight sign choices as the [moving-point check](motion.md#removing-the-centre-height). The changes are as follows.

1. The point $(0,0.02,z)$ is inside by the margin and disk estimates. An upper face $f$ violated at $U$ has $Z_f>0$ and $X_f+0.8Y_f<0$ by comparison with the contained shifted mark.
2. Split each centre interval at $0$ and $0.25$. Use the five bottom points from the motion check and the bottom points with horizontal coordinates $(d,d)$ for $d$ in $\lbrace 0.001,0.002,0.005,0.01,0.02,0.05,0.1,0.15\rbrace$. On the interval $u\ge0.25$ also use $(0.505,0.02)$ and $(0.528-0.93d,d)$. These are in the forbidden hull because its right boundary at height $d$ is $0.528-0.92d$.
3. For each bottom point $(a,b,-0.5)$ put $\ell=\min(a,b,0.019)$. At height $z$ the whole square of coordinate radius $\ell$ around $(a,b)$ is inside. Each offset is bounded by its row margin or by $0.30$, using $0.528+0.019-0.25<0.30$ for the extra points. Apply the [inner box](../../../SquarePacking/CubePacking/Geometry/MatrixBounds.lean#L60), [rectangle](../../../SquarePacking/CubePacking/Geometry/DiskBounds.lean#L219) or inscribed ball. Thus a violated lower face $m$ satisfies $Z_m>\ell\sqrt{1-Z_m^2}$ and in particular $Z_m>\ell/2$.
4. Apply the height elimination in the motion argument to the upper coordinates $(0,0.02,0.5)$ and each possible lower face. With $G=aX_m+bY_m$ the necessary inequality for $m\ne f$ is

```math
0 < Z_mZ_f-(Z_m+Z_f)/2
 +(Z_fX_m-Z_mX_f)u+(Z_fY_m-Z_mY_f)v
 +0.02Z_mY_f-Z_fG.
```

For $m=f$ it is $Z_f-1+0.02Y_f-G>0$. A nonpositive interval upper bound rules out that pair.

**The projected cuts.** Use the motion argument twice with $(L,H,k)=(X,Y,0.02)$ and $(Y,X,0)$. In both orders the first horizontal coordinate of $U$ is nonnegative. When $B=-L_f>0.94$, the supporting edge normal $(P,Q)=\pm(Z_n,-H_n)$ for some $n\ne f$ must have $Q>0$. Indeed, for $d=|H_f|\le0.35$ the wall and centre bounds give

```math
|k-c_H|\le d_H\le(1-d+d^2)/2,\qquad
\frac{B}{\sqrt{1-Z_f^2}}\ge1-\frac{d^2}{0.94^2}\ge1-d+d^2.
```

Here $d_H\ge1-\sqrt3/2>0.12$ and the other two entries of row $H$ have absolute sum at least $\sqrt{1-d^2}$. Consequently $`|Z_n|\,|k-c_H|\le B/2`$. A nonpositive $Q$ cannot yield a strict violation. The program tests the projected cut for every remaining sign and column, with no height increment. The [recorded traversal](cross/expected.txt) excludes all choices in 4,531,612 nodes to depth 30.

## The near-horizontal argument

For $Z_1\le0.05$ use the [side face estimates](motion.md#side-face-estimates) with

```math
R=\begin{pmatrix}A&a&r\\ b&B&t\\ -p&-q&C\end{pmatrix},\qquad
P=\max(|p|,|q|)\le0.05,\quad C>0.
```

Here $A,B\ge0.70$, $|a|,|b|\le0.71$, $1-C\le1.002P^2$. The determinant is positive since $AB-ab=\pm C$ and $|ab|\le0.71^2<C$.

At the missed bottom point $(0.1,0.1,-0.5)$ both side tests hold, so $Cz>-0.8P$ and $H=-z\le0.803P$. At $U$ the second lower-face excess satisfies $L_y\le-0.014+1.343P^2<0$. The first excess satisfies

```math
L_x(U)\le-0.017|b|+|pq|/2-C|p|/2+p(0.5-z).
```

Indeed in the side face estimate the coefficient for positive $b$ is at most $1.18P^2-0.02<-0.017$ and the negative case gives a stronger bound. If the top projection exceeds $0.5$, then $Cz<P$. Otherwise $L_x(U)>0$, giving $p>0$ and $z<|q|/2+(1-C)/2$. Thus $P>0$ and $|z|\le1.01P$. The [bottom test depending on the signs of $r,t$](motion.md#locating-the-two-violations) now gives

```math
(1-C)/2+ru+tv-CH>0.2P^2+0.16(r_++t_+).
```

This proves the upper test at $U$. Hence $L_x(U)>0$, $p>0$, $|z|\le0.803P$ and $0.017|b|<1.33Pp$. It follows that $|b|<79Pp$, $A>0.978$ and $r=(Cp-bt)/A>0$. Also $u>0.27$, since the bound $v\le0.5-0.29|b|+0.6P^2$ gives $b(v-0.02)\le0.196$ and $p(0.5-z)<0.028$.

Consider the missed point $(0.505,0.02,-0.5)$. The absolute first projection is at most $0.235+0.198\cdot0.48+0.05\cdot0.55<0.5$. The second projection is at most $0.71\cdot0.235+0.12+0.05\cdot0.55<0.5$. For its lower bound, if $a\ge0$, decreasing $0.505$ to $0.16$ only increases $L_y$. If $a<0$, the negative-coefficient estimate still applies since $0.505-u<0.235$ and $0.235-0.35+0.036<0$. Thus again $L_y\le-0.014+1.343P^2<0$.

Only the third lower face can be violated. Set $D=H+(1-C)/2$. Combine this violation with $L_x(U)>0$ and the wall bound on $u$ as in the [motion calculation](motion.md#incompatible-bounds-on-the-centre-height).

```math
\begin{aligned}
CD&<(u-0.505)r+(v-0.02)t-(1-C)^2/2,\\
pD&>A|a|/2-b(v-0.02+t/2).
\end{aligned}
```

Eliminate $D$ using $Cb+pt=-a$. Dropping a nonpositive term gives

```math
0<p(u-0.505)r-pt^2/2-CA|a|/2-a(v-0.02+t/2).
```

But $u\le0.5$ and $p,r>0$. Also $|v-0.02+t/2|<0.482<CA/2$ by $v\ge-0.1$, $v\le1-(|b|+B+|t|)/2$ and $1-B\le0.42|b|+1.18P^2$. This contradiction covers the remaining orientations. [The near-horizontal inequalities](near.py) also work for the shorter hull with tip $.524$. Its extra point is $(.524-.95\cdot.02,.02,-.5)$. [Lean](../../../SquarePacking/CubePacking/Seventeen/Paths.lean) checks the hull inclusions, and the [tilted inequalities](tilted.py) accompany the [shorter interval test](../sixteen/forced-points/cross196.cpp).
