# Selector certificates for 281 and 316 unit squares

**Hakan Karakuş · 25 December 2026 · Computer-assisted proof**

**Proposition.** For $k\in\lbrace 17,18\rbrace$ we have $s(k^2-8)=k$ for freely rotated unit squares. Consequently $s(n)=17$ for $281\le n\le289$ and $s(n)=18$ for $316\le n\le324$.

This computer-assisted proof uses [verify.cpp](verify.cpp) with the field and credit files in each of the [17](17) and [18](18) directories. The geometric and numerical justification follows. The [Lean proof](../../../../SquarePacking/Finite/EightDeletions/Selectors.lean) establishes the counting argument and point test. It takes the field mass including points and the single-tile inequality as hypotheses. See [verification and sources](README.md) for the external checks.

## 1. Strict compression and the budget

A $k\times k$ grid with eight cells deleted gives the upper bound. Given a packing in side $L<k$, dilate the whole configuration by a factor strictly between $1$ and $k/L$ and center it in the open board $(0,k)^2$. Replace each enlarged tile by its concentric closed unit square in the same orientation. The closed tiles are now pairwise disjoint. Since there are finitely many, the minimum clearance between tiles and from the board boundary is positive. Small rotations about the centers preserve disjointness and containment, so we may suppose no tile is parallel to the board.

We assign a charge to each tile. The main part comes from a measure on direction selectors. The rest consists of point masses that cover exceptional center cells. We check that every tile is charged at least one and every pairwise disjoint family is charged strictly less than $k^2-8$ in total. This contradicts the assumed packing. Monotonicity gives both intervals.

## 2. Direction selectors and their cost

A selector consists of an anchor $p$ and an odd, positively homogeneous piecewise linear function $F$ on direction vectors. A tile $Q$ claims the selector if for every vector $n$,

```math
\min_{z\in Q} n\cdot z\;\le\;n\cdot p+F(n)\;\le\;\max_{z\in Q} n\cdot z .
```

Two disjoint compact convex tiles cannot both claim it. Strictly separate the tiles by a line and take its normal as $n$. Their projection intervals are disjoint. Hence the integrated selector charge of a disjoint family is bounded by the total weight of the field. With $F=0$ this reduces to ordinary point containment.

Use $E=2^{26}$, $G=20E$, $T=997920000$. Positions and values of $F$ are in units of $1/G$. Each table row stores seven integers $h,a,b,f,g,c,d$ followed by $10k$ weights. In the geometry below, the letters denote the decoded real values. The anchor is $(X,h)$. On the two horizontal and the two vertical rays $F=0$. The six values below, oddness and linear interpolation on cones determine $F$.

| $n$ | $(8,1)$ | $(1,1)$ | $(1,8)$ | $(-1,8)$ | $(-1,1)$ | $(-8,1)$ |
|---|---:|---:|---:|---:|---:|---:|
| $F(n)$ | $a+7f$ | $a$ | $a+7g$ | $b+7d$ | $b$ | $b+7c$ |

For a fixed tile the projection endpoints are piecewise linear in $n$, changing formula only on the tile normal rays. On each cone of the common subdivision the inequalities are linear in $n$. Thus it suffices to use the displayed rays, the axes, the tile normals and their negatives. If $f=g=c=d=0$ the four extra rays next to the axes are redundant. For $F=0$ the tile normals alone suffice.

The entry $w_i$ gives **total mass** $w_i/T$ uniformly on $i/20\le X\le(i+1)/20$, with $0\le i<10k$. Shared endpoints have zero one-dimensional measure. Include all eight square symmetries with multiplicity. For an isometry with orthogonal part $U$, move the anchor by the isometry and replace $F(n)$ by $F(U^\mathsf{T}n)$. The two coordinate reflections exchange $(a,f,g)$ and $(b,c,d)$, with an additional negation for the reflection of the height. The program makes those four copies and counts their quarter-turn images using local coordinates $(y,k-x)$. The resulting field is invariant under the full group. Its mass in ticks is $8\sum w_i$.

## 3. Reduced domain and exceptional cells

Reflect a tile to put its center in $[1/2,k/2]^2$. Express its angle modulo a right angle in $[-\pi/4,\pi/4]$. Transpose the coordinates if necessary for a positive angle. For $t=\tan\theta$ and $\sigma=\sqrt{1+t^2}$ we therefore have

```math
0<t\le1,\qquad R(t)=\frac{1+t}{2\sigma},\qquad R(t)\le x,y\le k/2.
```

In the checker the two center coordinates each have $10(k-1)$ intervals
$I_i=[(10+i)/20,(11+i)/20]$. The slope endpoints are $0,1/32,1/8,1/4,1/2,1$. This gives $5\cdot[10(k-1)]^2$ initial boxes, hence 128,000 and 144,500 respectively. At zero the checks use one-sided bounds for positive slopes.

A record $(a,b,m)$ in the credit file adds mass $m/T$ at the point

```math
\left(\frac12+\frac{a}{40},\frac12+\frac{b}{40}\right)
```

and at its seven other square images, counting multiplicity. Each point is an ordinary unshifted selector. Its cost with images is $8m$ ticks. The same point can cover several nearby center cells. Two disjoint tiles cannot both contain it.

To test whether a point covers a whole cell, use units of $1/40$ from the lower corner $(1/2,1/2)$. The cell is $[2i,2i+2]\times[2j,2j+2]$. The reflection of an index $a$ is $40(k-1)-a$. For an image with indices $(u,v)$ the farthest squared distance to a center in this cell, in the same units, is

```math
(1+|2i+1-u|)^2+(1+|2j+1-v|)^2.
```

If this is at most 400, the image lies in the closed radius-$1/2$ disk of every tile with center in the cell, for every slope. The program adds $m$ to the credit for that cell. The test is conservative and it is harmless to omit points which a particular tile does contain. The full point set with multiplicities is invariant under the board symmetries, so the reduced calculation applies to the original tile as well.

If the total guaranteed point credit in a cell is $C_{ij}$ ticks, the goal for the field there is $\max(0,T-C_{ij})$. The strict budget check is

```math
8\sum w_i+8\sum m < (k^2-8)T .
```

## 4. Horizontal slices of the claim set

Write $v=y-h$, $u=X-x$, $J=\sigma/2$, $M=\min(7t,1-t)$. The tile's support function relative to its center is

```math
S(p,q)=\frac{|p+tq|+|q-tp|}{2\sigma}.
```

Each test is $|pu-qv+F(p,q)|\le S(p,q)$. For the normals $(1,t)$ and $(-t,1)$ this gives $u\le A$ and $u\le C$, where

```math
A=J+t(v-a)-fM,\qquad C=(J-v)/t+b+dM/t.
```

For a shifted row also require $|v|\le R$. The horizontal axis and the two diagonals give three more upper bounds on $u$.

```math
R,\quad 1/\sigma+v-a,\quad 1/\sigma-v+b.
```

For the four additional rays when needed put

```math
P=\frac{8+t+|1-8t|}{2\sigma},\qquad N=\frac{9+7t}{2\sigma}.
```

The additional bounds are

```math
(P+v-a-7f)/8,\quad (N-v+b+7c)/8,\quad N+8v-a-7g,\quad P-8v+b+7d .
```

Call the resulting minimum $U$. Replacing $v$ and all six shift coefficients by their negatives gives the upper bound $V$ on $-u$. The available interval is $[x-V,x+U]$, empty if reversed. For unshifted rows use just $A,C$ and their counterparts. Repeating in the rotated coordinates counts the vertical copies.

## 5. Bounds on a continuous box

### Coordinates and subdivision

The slope is in $[\alpha,\beta]$. Each center coordinate varies between two affine functions $q+zt$ of slope. Use two independent parameters in $[0,1]$ to interpolate between the lower and upper functions for $x,y$. Together with the normalized slope these give a cube. The eight vertex weights are the products of the three linear interpolation weights. They are common to all rows and both orientations.

For the first slope band split a coordinate interval $[l,r]$ at $l+t/2$ and $r-t/2$. The three intervals cover it since $t\le1/32<1/20$. Later subdivisions either bisect the slope interval or use a shared rounded affine midpoint. The latter is used only when between its two parents at both ends. Rounding need not produce an exact midpoint to preserve coverage. Resource limits reject an unresolved box.

Centers below $R(t)$ are impossible. This function is increasing and concave on $[0,1]$. A constant lower edge may therefore be raised to a rounded-down $R(\alpha)$ for a band with constant edges. For a lower intercept of $1/2$ use

```math
\frac{R(t)-1/2}{t}=\frac{1+\sigma-t}{2\sigma(1+\sigma)} .
```

This is nonincreasing, so a lower approximation at $\beta$ gives a valid affine lower edge. The expression decreases with $\sigma\ge1$ at fixed $0\le t\le1$. The program uses an upper approximation to $\sigma$ and rounds down. A proposed cut is applied only if below the upper edge throughout. An interval strictly below the required lower edge throughout can be discarded.

### Endpoint inequalities

For each row let $r_i,l_i$ be the right and left bounds computed at the eight vertices. For a general parameter triple let $r,l$ denote their weighted interpolants. We need $r\le x+U$ and $l\ge x-V$. It suffices to lower-bound the two extents. At fixed $t$ the individual tests are affine in the two center coordinates. Thus we can work along each affine choice of edges as $t$ varies. If several upper limits enter a minimum, the interpolation of the vertex minima lies below the interpolant for **each** limit. This proves the assertion for the minimum as well.

* A shifted row is used only if $|v|\le R$ at all vertices. Concavity of $R$ and convexity of the absolute value imply validity throughout. An alternative sufficient endpoint test uses $(2+t^2)|v|\le 1+t$ since $2\sigma\le2+t^2$.
* If a twice differentiable function satisfies $g''\le M$ with $M\ge0$, its secant minus $M(\beta-\alpha)^2/8$ is a lower bound. This follows by applying concavity to $g-Mt^2/2$.
* Write $y=q+zt$. In $A$ the shift term is affine on either side of $1/8$, and the only curvature comes from $J+zt^2$. Since $J''=1/(2\sigma^3)\le1/2$, subtract $\max(0,z+1/4)(\beta-\alpha)^2/4$ at both endpoints. For the opposite extent replace $z$ by $-z$.
* For the steep normal use $J/t=1/(2t)+t/[2(1+\sigma)]$. The last summand is concave since its derivative is $1/[2\sigma(1+\sigma)]$. For $t\le1/8$ the remaining expression in $C$ is $(1/2-q+h)/t-z+b+7d$. For $t\ge1/8$ it is $(1/2-q+h+d)/t-z+b-d$. The opposite extent follows by negating $v$ and the shifts. For a positive coefficient of $1/t$ use the tangent to $1/t$ at the midpoint, or at $\beta$ if $\alpha=0$. At the endpoints the midpoint tangent has values $4\beta/(\alpha+\beta)^2$ and $4\alpha/(\alpha+\beta)^2$. With a zero left endpoint the tangent at $\beta$ gives $2/\beta$ and $1/\beta$. These bounds are for $t>0$. At a zero left endpoint rows with $|q-h|>1/2$ on either edge are skipped, so no negative coefficient needs division by zero. For a negative coefficient use the secant of that concave term. Lowering a nonnegative coefficient to at most one or lowering either endpoint of a tangent contribution to at most two preserves a lower bound.
* $1/\sigma$ is concave up to $t=1/2$, and its second derivative $(2t^2-1)/\sigma^5$ is bounded above by one on the whole interval. On bands above $1/2$ apply the secant loss with $M=1$. The functions $R,P,N$ are concave separately on the two ranges cut at $1/8$. Indeed $(a+bt)/(2\sigma)$ has second derivative $[a(2t^2-1)-3bt]/(2\sigma^5)$. For $P$ use $(a,b)=(9,-7)$ below $1/8$ and $(7,9)$ above. For $N$ use $(9,7)$, and for $R$ use $(1,1)$.

All vertex bounds are rounded inward for the available interval. The vertical scan reverses the reflected coordinate and then restores the vertex order. Thus its interpolation weights refer to the very same three parameters as the horizontal scan.

## 6. From endpoint bounds to mass

For a row the guaranteed interval is $[l,r]$ when $l\le r$, empty otherwise. For one constant-density segment $[a,b]$ a signed lower bound on intersection length is

```math
\min(r,b)-\max(l,a).
```

It is concave in $(l,r)$, so the vertex interpolant is a lower bound, even if some vertex values are negative. Zero is also valid. A single choice between these lower bounds must hold for all eight vertices simultaneously. The program includes terms with eight nonnegative values and may include selected mixed-sign terms. The greedy rule affects speed only. Every chosen signed term is used as a complete vector.

When $l_{\max}<r_{\min}$ the common interval $[l_{\max},r_{\min}]$ has a fixed exact mass. For the right extension replace the density on each successive piece by the minimum of all densities encountered so far, starting at $r_{\min}$. The integral of this reduced density as a function of the moving right endpoint is concave because its slopes are nonincreasing. Its vertex values therefore give a valid interpolated lower bound. For each piece, the leftover nonnegative density can be treated by the preceding signed formula, using the fixed start of the extension. On the left use the same argument with distance increasing to the left. If the two moving ends each stay in one segment, direct prefix subtraction is affine. The checker sometimes skips a row or a contribution. All actual masses are nonnegative, so skipping is safe.

The sum of all chosen vertex vectors is a lower certificate with the same interpolation weights. Its smallest coordinate bounds the field charge throughout the box. When this minimum reaches the cell goal the box is closed. Otherwise both children must pass.

## 7. Integer implementation

The slope tick is $1/D$ for $D=2^{27}$, so $G=10D$ and $H=G/2$. For $t=j/D$ the code obtains $s=\lfloor\sqrt{H^2+25j^2}\rfloor$. The floating-point square root only initializes a guess. Two integer loops ensure $s^2\le H^2+25j^2<(s+1)^2$. Thus $s\le GJ<s+1$. In a positive quotient the program uses $s+1$ in the denominator for a lower bound and $s$ for an upper bound. Fixed-point reciprocals have denominator $2^{32}$ and are rounded down before multiplication by nonnegative coefficients. Losses are rounded up. Negative quotients use floor division. Arithmetic right shift is required and checked at compile time. The charge test compares the weighted tick lengths to $E\max(0,T-C_{ij})$ because a segment has length $E$ in coordinate ticks.

The following bounds detail the integer sizes used in the computation.

* Raw coordinates are at most $18G$, slopes on coordinate edges have magnitude at most $G/2$, and heights examined by the scan are within $R(\beta)+3/G$ of the coordinate range. That range has width at most $1/20$, since every child stays inside its original cell. Thus there are at most 32 consecutive height indices and $|v|<1$ for the endpoints of interest. The intercept can differ from the endpoint by at most $1/2$.
* The loader checks each absolute shift against $G/4$ and each weight against $10^8$. The dot products of a shift with slope ticks, the squares for the root bound, the terms $G(H+5j)$, the edge differences times $D$ and the signed numerators in `steep` fit in 64 bits. In particular $G^2<1.81\cdot10^{18}$ and $2\cdot2^{32}D<1.16\cdot10^{18}$. Higher products for the tangent, wall cut, curvature, axis test and long rays use signed 128-bit integers. Even the axis test has magnitude below $2^{120}$.
* A very negative steep bound can give a reversed interval. Its magnitude before the early range test is below $3GD+10G$. The code discards the row if any right endpoint is below $-2G$ or any left endpoint exceeds $(k+2)G$. The opposite endpoint bounds follow already from the shallow tests. Thus an individual signed length times weight has magnitude at most $22G\cdot10^8<3.0\cdot10^{18}$.
* The loader checks that all rows in any 32 consecutive heights together weigh at most $22\cdot10^9$ ticks in one scan direction. At a vertex the sum of positive contributions is bounded by all those weights times $E$ for each of the two scans, below $3.0\cdot10^{18}$ combined. The running minimum stays nonnegative whenever a signed vector is added. A trial addition also fits in signed 64 bits. Aggregate budget calculations use ticks without the factor $E$.

## 8. Conclusion

The [full runs](README.md#replay) close every box in all five slope bands. Including the supplementary points, the two charges available on the board satisfy

```math
\frac{280378745800}{997920000}<281,\qquad
\frac{315326047760}{997920000}<316.
```

Thus the disjoint tiles of Section 1 would require more charge than the board supplies. The grids attain both lower bounds.
