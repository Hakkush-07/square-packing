# Deleting nine squares from grids of sides 17 through 26

The method of line selectors, the angular charts and the integer corner bounds follow Joost de Winter's [side-13 verifier](https://github.com/JoostdeWinter/square-packing/tree/88ddc204d139548c90fc456b554d6affcb77dbc6/s161_proof) and [description for side 8](https://github.com/JoostdeWinter/square-packing/blob/88ddc204d139548c90fc456b554d6affcb77dbc6/s58_proof/PROOF.md). The [geometric verifier](verify.cpp) bounds each tile’s claim on a family of lines. The [driver](verify.py) checks the supplementary point weights, compares the total mass with the target, and constructs the measures for sides 24 and 26 from side 25. See the [replay instructions](README.md) for the input files and commands.

## 1. Reduction and counting

Let $s(n)$ denote the least side length of a square containing $n$ unit squares with disjoint interiors. Rotations are unrestricted. For $17\le k\le26$, deleting nine cells from the $k$ by $k$ grid gives $s(k^2-9)\le k$.

Suppose there is a packing in side $L<k$. Scale the board and squares by $k/L$, then replace each square by its concentric unit copy. These closed copies now lie in disjoint open interiors inside the open board. Small perturbations of their angles keep them there. Thus it suffices to exclude $k^2-9$ pairwise disjoint closed, tilted unit squares in $(0,k)^2$. The charts also include tiles touching the walls, as required by [the Lean coverage statement](../../../SquarePacking/Finite/NineDeletions/Selectors.lean#L58).

A selector assigns a real number $q(v)$ to each direction vector $v$, homogeneously and oddly. A tile $T$ claims it if

```math
\min_{p\in T}p\cdot v\le q(v)\le\max_{p\in T}p\cdot v
```

for every $v$. Strict separation of two disjoint compact convex sets supplies a direction with disjoint projection intervals. Consequently the two tiles cannot claim the same selector. A nonnegative measure of mass $M$ that gives each tile weight at least $\theta$ therefore excludes $k^2-9$ such tiles whenever $M<(k^2-9)\theta$.

## 2. The measure

For a horizontal line at height $h$ put

```math
q(v)=Xv_1+h v_2+f(v).
```

The shift $f$ vanishes on the coordinate axes. In the upper half-plane its values are tabulated on the rays $(a,b)$ and $(-a,b)$ with

```math
(a,b)=(8,1),(4,1),(2,1),(1,1),(1,2),(1,4),(1,8).
```

It extends linearly on each sector between consecutive rays, including axes, and oddly to the opposite half-plane. A data row gives the zero-based line and interval indices, a density numerator and 14 shift numerators in the displayed order, positive horizontal coordinates first. The height and interval arrays use units $1/20$, densities use $1/W$ with $W=2^{24}$ ($2^{25}$ at side 20) and shifts use $1/128$. Each row assigns its density times $dX$ on its interval.

Include all eight images under square symmetries, with multiplicities. For an affine symmetry $p\mapsto Ap+b$ transform the selector by $v\mapsto q(A^Tv)+b\cdot v$. Equivalently, test the original selector on all eight images of a tile. The line mass is

```math
M_0=8\sum w\,|I|.
```

The code groups equal shifts on each line and decomposes the piecewise constant density into a sum of constant layers. Subtracting the minimum over a positive run leaves a nonnegative residual and removes at least one positive entry. This terminates and preserves every integral.

Further point selectors have the form $q(v)=P\cdot v$. They are claimed exactly by tiles containing $P$. Their locations and weights are explained in Section 6.

## 3. Claims on one interval

Reflect the centre into the lower left quarter, then, if necessary, interchange coordinates. A representative has centre $(x,y)$ with $x,y\le k/2$ and side slope $0<t\le1$. Put $r=\sqrt{1+t^2}$ and $R=(1+t)/(2r)$. Both centre coordinates are at least $R$.

An image has centre $(u,v)$, with side normals $(\sigma,t)$ and $(-\sigma t,1)$ where $\sigma$ is $1$ or $-1$ according to reflection parity. For a direction $(a,b)$ let

```math
H=\frac{|\sigma a+bt|+|b-\sigma at|}{2r}.
```

This is the support radius of the tile. With $d=h-v$, the required projection inequality becomes

```math
|a(X-u)+bd+f(a,b)|\le H.
```

It suffices to test the two axes, 14 shift rays and two normals. In each sector cut out by these directions and their negatives, both sides of each signed inequality are linear. Its bounding rays thus imply the inequality throughout the sector.

The vertical axis requires $|d|\le R$. The remaining tests give the intersection of intervals in $X$, say $[L,H']$, possibly empty. For a density interval $[A,B]$ the claimed length is the positive part of

```math
\ell=\min(H',B)-\max(L,A).
```

This is the computation in the image loop of `value`.

## 4. Bounding a box of placements

A chart has $x=(1-\lambda)(a_0+b_0t)+\lambda(a_1+b_1t)$ and a similar formula for $y$ using $\mu$. A box specifies an interval for each of $\lambda,\mu,t$. A separately concave function on a box is bounded below by its smallest corner value, by minimizing one variable at a time.

Construct separately concave lower estimates of all right ends and separately convex upper estimates of all left ends. Minimum preserves concavity and maximum preserves convexity, so these yield a separately concave minorant of $\ell$. For each interval and image one can choose this minorant or the constant zero for the entire box. The code chooses zero if the eight signed values have nonpositive sum or if it omits the interval. It then **sums before minimizing over the eight corners**. A negative summand at a corner is allowed. Replacing individual negative corner values by zero without a proof would be unsafe.

The margin $R-|d|$ is separately concave. When all its corner bounds are nonnegative, the line meets every tile. Otherwise cap the minorant by $C(R-|d|)$ with a fixed positive $C$ on the box. This gives a nonpositive bound wherever the line misses the tile. For zero shift the true endpoint intersection already enforces this condition, since the normals describe the tile.

The endpoint formulas are affine in each spatial parameter separately. For the slope interval $[t_0,t_1]$ write $\delta=t_1-t_0$. If a right end has second derivative at most $c\ge0$, subtract $c(t-(t_0+t_1)/2)^2/2$. This gives a concave minorant and costs $c\delta^2/8$ at each endpoint. Apply the same rule to the negative of a left end. The following bounds justify the corrections in `value`.

* $R''=-(1+3t-2t^2)/(2r^5)$, so the horizontal axis needs no correction.
* The flatter normal gives a signed affine shift, a term $\pm dt$ and $r/2$ in the right end. An upper bound is $1/2+2\max|\beta|$, where $\beta$ is the slope of the image's vertical coordinate.
* The fixed rays have constant projection signs on each range cut at $1/8,1/4,1/2,1$. Write $H/|a|=(p+qt)/r$ on such a range. Here $p\ge0$, $|q|\le\sqrt{(a^2+b^2)/2}/|a|$. Equivalently write the expression in angle $\alpha=\arctan t$ as a sinusoid of this amplitude. Its second derivative in $t$ is the sum of a nonpositive term and a term at most the amplitude times $2t/(1+t^2)^2$. The latter factor is at most $\min(2t_1,0.65)$.
* For $t_0>0$ the steeper normal gives a right end of the form $(A+Bt+r/2)/t$ up to an affine term. Differentiation gives an upper bound $2(A+r/2)/t^3$ on its second derivative. The code takes the positive part after maximizing $A$ over the spatial parameters and $r$ at $t_1$, using $t_0$ in the denominator. This yields the factor $\delta^2/(4t_0^3)$.

Each sector interpolation is exact in principle by a two-by-two linear system. Its determinant in this fan is 1, 2 or 4.

## 5. Covering the domain, including arbitrarily small positive slopes

For $1/128\le t\le1$ the code cuts the slope interval into adjacent ranges at the sector boundaries and additional dyadic values. On each range a chord rounded down lies below $R$, by concavity. Each centre coordinate runs from this line to $k/2$, using eight initial parameter intervals. This covers a slightly larger region than necessary. The geometric inequalities above hold on that larger region too.

For $0<t\le1/128$, put a critical coordinate at $1/2$, at $k/2$ and wherever a coordinate plus or minus $1/2$ agrees with a line height or interval endpoint, including reflections. All such values are multiples of $1/20$. Around each critical value $a$ take the chart $[a-2t,a+2t]$. Between consecutive ones $a<a'$ take $[a+2t,a'-2t]$. The gap is nonnegative because $4/128<1/20$. The first chart starts on a lower chord of the wall, and the last stops at $k/2$. These charts meet exactly at their shared boundaries. The verifier uses shorter slope ranges for the charts incident to the wall. The real critical intercepts in this description are exact multiples of $1/20$ even though their evaluations in the program are rounded.

For a box whose slope interval starts at zero, the following one-sided bounds avoid a division by zero. Put $v=v_0+\eta t$ for the vertical coordinate of the image. The steep shift divided by $t$ is constant here, by linearity between the axis and the nearest ray. The singular terms in a right end or the negative of a left end have the form

```math
\frac{1/2\pm(h-v_0)}{t}+\frac{r-1}{2t}.
```

* In a chart about a critical intercept $v_0$ with $|h-v_0|=1/2$, one numerator vanishes and the other is 1. The latter gives a redundant bound since $1/t\ge128$ while $|\eta|\le2$, the absolute shift quotient is at most 2 and the horizontal axis already cuts at $R<1$. For the former use $(r-1)/(2t)=t/(2(r+1))\ge (1-2^{-16})t/4$. The line condition can be divided by $t>0$. The lower bound $(R-1/2)/t\ge 1/2-65t/256$ follows from $1/r\ge 1-t^2/2$. These bounds extend to the limiting endpoint zero.
* If the distance at zero is at most $1/2$ throughout the spatial interval, the two numerators are nonnegative. Replace $t$ in the first denominator by the upper endpoint and omit the second term. In a critical chart with strict inequality the distance at zero is at most $9/20$, and a displacement at most $2/128$ keeps the line in range. In a gap chart there is no interior critical intercept. When the line is in range at zero on the gap, its endpoints remain in range as they move inward. Thus the line condition holds throughout.
* A line may always be omitted. This takes a zero lower bound on its nonnegative claim.

These replacements are separately affine before the minima and maxima are taken. The corner argument applies to them on the closed parameter box. It bounds actual claims for every positive slope, however small.

## 6. Point weights and the finite cover

Except for the inherited corner handled in Section 8, for each terminal box `value` returns a signed lower bound $z$ for its line claim and may also identify one point $P=(i/2,j/2)$ of the half-unit grid. It accepts that point only if the entire hull of both centre coordinates lies within $11/32$ of the corresponding coordinate of $P$. The centre coordinates are separately affine, so corner extrema with the code's rounding allowance give the required hull. Then

```math
\|P-(x,y)\|_2^2\le 2(11/32)^2=242/1024<1/4.
```

Every square contains the closed disk of radius $1/2$ around its centre. Consequently every tile in this box claims the point. The orbit index sorts $i,j$ since reflection in the diagonal exchanges them.

On sides 20, 21 and 22, if $z<\theta$, assign the point the deficit $\theta-z$. The same grid point orbit can be used by many parameter boxes. Its weight $p_{ij}$ is the **maximum** of the deficits assigned to it, because every tile in any one of these boxes already contains the indicated point. At sides 21 and 22 we include the assigned weight once at each distinct image. The side-20 certificate pays for all eight images, even when some coincide. A symmetry of any covered tile therefore receives at least the assigned weight from a single transformed point. Each leaf uses at most one point weight. On sides 21 and 22 the resulting mass is

```math
M=M_0+\sum_{i\le j} m_k(i,j) p_{ij},\qquad m_k(i,j)=(2-[i=j])(2-[i=k])(2-[j=k]).
```

Here $0\le i\le j\le k$. Swapping different coordinates gives a factor of two, and each coordinate off a middle axis contributes a further factor of two from reflection. At side 20 use $m_k(i,j)=8$ throughout. Repeated copies of line selectors always count with full multiplicity.

On sides 17–19, 23 and 25 the half-grid test remains a prerequisite for using a point supplement. There is more freedom in paying the deficit. Round the two centre intervals outward to a rectangle $[a,b]\times[c,d]$ in fortieths of a unit. For every such rectangle record the largest required deficit from its leaves, together with the integer bounds $a,b,c,d$.

The file for supplementary weights on these sides gives triples $i,j,w$ with $0\le i\le j\le 5k$. Use each distinct symmetric image of $(i/10,j/10)$ once with mass $w/E$. Now $m_k$ above uses $5k$ in place of $k$. Old point weights carried over under Section 8 are included separately, with coordinates converted from halves to tenths. A point with indices $i,j$ in either order can contribute to the entire rectangle if

```math
\max\lbrace |a-4i|,|b-4i|\rbrace^2+\max\lbrace |c-4j|,|d-4j|\rbrace^2\le400.
```

This says that the farthest possible centre is within half a unit.

For sides 17–19 and 25 the verifier also records an outward slope interval $[u/128,v/128]$ and groups requirements by both centre rectangle and slope interval. There is an additional sufficient test for a point to belong to the entire family of tiles. With $X=4i-40x$ and $Y=4j-40y$, form the two projections

```math
128X+sY,\qquad 128Y-sX.
```

Let $`D_*`$ be the maximum absolute value of either projection for $s=u,v$ and at the four corners of the recorded rectangle. The expressions are separately affine, so this controls all intermediate values. If

```math
D_*^2\le400(128^2+u^2),
```

then for every allowed $t$ each projection of the displacement from the centre onto a unit tile normal has absolute value at most $1/2$. This is precisely containment in the tilted square. On side 23 the verifier uses only the disk test.

For sides 17–19 the driver enumerates physical points on the whole board. It folds each position to its orbit representative for lookup. Several images of the same representative may contribute because each distinct image carries its own mass. At sides 23 and 25 the driver restricts the search to the lower left quarter and uses each orbit at most once per requirement. It sums the qualifying weights and checks that they cover the full deficit in every box. The same weight can help in multiple boxes, since each box gives a bound for one possible tile.

### Subdivision trees

The forest files encode bisections in preorder. Four two-bit marks fit in a byte, least significant first. Marks 0, 1 and 2 bisect the first spatial parameter, the second spatial parameter and the slope, respectively. Mark 3 terminates a branch. The two children share the same midpoint and retain the other coordinates. The verifier rebuilds the initial charts itself, traverses both children of each split and checks that the streams end with only zero padding. The first forest has 4,736 roots at sides 17–19, where the verifier bisects the initial slope ranges above $1/16$ once more. It has 2,944 roots at the other sides. The second has one tree for each remaining initial box, which the verifier computes from the grid. Coverage follows by induction over these finite trees. No information about the value of a bound is encoded in a tree.

The stored trees specify a partition. They can be generated with trial weights different from the ones in the certificate. Only the final table enters the verification. For $k<19$ the verifier can bisect a stored leaf further. When the line estimate is insufficient, the routine `choose` selects a parameter by comparing scaled widths. The routine `halve` forms both closed halves at the same midpoint. **Both** recursive calls must succeed. This process ends at depth 49 at the latest for the extra bisections. From $k=19$ onwards the verifier uses the stored trees directly.

On sides 17 and 18 the verifier keeps the largest point request seen so far for each nearby half-unit grid point. The array `prior` and the small depth-dependent tolerances only decide when to try subdividing. These values provide no mass. On these two sides every terminal box below the threshold must independently yield a valid rectangle, slope range and positive deficit. The accounting step checks the full deficit using only the stated point weights. A stored forest of $L$ leaves with $b$ additional bisections has $L+b$ final leaves. Each bisection adds two calls to the line estimator, so the total number of evaluations is $L+2b$.

## 7. Integer arithmetic

Write $D=2^{40}$ for the coordinate scale, $W$ for the density scale from Section 2 and $E=2^{26}W$ for the total-weight scale. The verifier rounds each signed length down to units of $2^{-26}$ before multiplication by its density. For the rational target $p/q$ in the final table row, both programs independently compute the threshold

```math
\theta=\frac{\lceil Wp/q\rceil}{W},\qquad E\theta=2^{26}\lceil Wp/q\rceil.
```

The following details explain the rounding bounds used in the source. They are also useful when comparing the program to the earlier verifier.

* `divLow` and `divUp` implement directed integer division. A floating-point initial guess of an integer square root is corrected by integer comparisons on both sides. Floating-point choices of cuts are converted to dyadic values and checked for order and coverage. The wall inequality is checked at both ends by integer arithmetic. Printed decimals have no role in acceptance.
* A chart intercept is rounded down by less than one tick. Interpolating the intercepts and slopes costs less than one further tick in each, and multiplying the slope by $t$ costs less than one tick. Thus a computed centre coordinate differs by less than four ticks. A line height or interval endpoint costs less than one tick. The endpoint bounds take eight ticks inward and the signed interval length loses another two. For example, the upper approximation to $R$ is within two ticks, so the eight-tick allowance more than compensates for the use of its negative on the left and the error in the horizontal centre. For fixed rays the factor $|b/a|$ is at most eight. The ray loss includes 42 ticks to cover the propagated distance error, and heights and shifts are evaluated with directed rounding. For the flatter normal there are 20 additional ticks. The steep endpoints use a guard of $16\lfloor1/t\rfloor+64$ ticks to cover the coordinate, reciprocal, root and interpolation errors. In detail, the computed $d/t$ differs by at most $5/t+28$ ticks, using $|d|\le26$ and rounding the two products separately. The half width contributes at most $1/(2t)+1$ ticks. Interpolation of the shift divided by $t$ contributes at most 19 ticks, since the two adjacent horizontal ray coefficients sum to at most 9 after division by the determinant and the shift is at most 2 in absolute value. The guard dominates their sum. The intercept term of the steep correction has ten extra ticks. On a zero-starting interval the intercept numerator is reduced by four ticks before division, and the result by a further 16 ticks. The singular case is identified using the integer grid indices.
* In a gap chart, an interval erroneously spanning the outside of a line at zero would have an endpoint beyond a critical value by at least $2^{-28}/20$, over 200 ticks. Indeed a gap contains no interior critical value and the minimum side of a parameter box is $2^{-28}$. This exceeds the intercept rounding and the four-tick tolerance in the test. The true intercepts on the closed gap therefore justify using the nonnegative numerators in Section 5.
* All length calculations and signed sums use 64-bit integers with selected products, divisions, square-root arguments and the initial mass calculation in 128 bits. In the positive-slope case $t_0\ge 2^{-16}$ and $t_1\le 2t_0$ are checked. Coordinates are between 0 and 26. Thus a reciprocal times a coordinate is below $27\cdot 2^{16}D$. The steep correction factor is at most $2^{14}$ up to upward rounding. On the small-slope charts the coordinate variation is at most $1/10$ and the largest line cap coefficient is $16\cdot 2^{16}$. On the regular charts this coefficient is at most 2048. The cap, its negative part in an eight-corner sum, and all endpoint tests fit in signed 64 bits.
* Each positive contribution is at most the full mass of its interval up to the downward rounding. Their sum is below $2^{60}$, since the verifier checks $M_0<512$ at side 20 and $M_0<1024$ elsewhere. A signed interval is used only when the sum of its eight lengths is positive. A negative term at a corner is therefore bounded in magnitude by the seven other positive terms combined, with at most one $2^{-26}$ length unit per interval from rounding. The total of the densities over all images is at most $20M_0$ because each input interval is at least $1/20$ long. Hence the negative magnitude is below $7\cdot 2^{60}+20M_0 W<2^{63}$. The point weights are accumulated separately. Python integers carry out the final mass comparisons without a word-size limit.

## 8. Reusing a corner

For the steps from 21 to 22 and from 22 to 23, set $e=19/2$. The driver checks the common density scale and compares thresholds. Suppose the previous measure proves the claim threshold $\theta$ on side $k-1$. Fix $e<(k-1)/2$. In $[0,e]^2$, only the base line selectors and their transposes can have positive mass. Every other image has at least one anchor coordinate at or above the old middle axis. The same statement holds on side $k$. The driver requires $e$ to be an interval endpoint in both tables. It compares the complete multisets of rows supported in this corner, including both endpoints, heights, densities and all 14 shift values. Any additional interval touching the corner just at an endpoint contributes zero there.

Copy the old point weights with $j/2\le e$ and combine them with new requirements by taking the maximum at each orbit. The point comparison is made in physical coordinates. All old points of the corner are present in the larger board at at least their previous weights.

The two axis tests force the anchor $(X,h)$ of every claimed selector into the bounding box of the tile. For the images they force the same inclusion for the transformed anchor. This uses the vanishing of the shift on both coordinate axes. Thus a tile in the larger board with both upper coordinate bounds at most $e$ has at least its old claim, since the entire tile is inside the smaller board and it cannot claim any mass based outside that corner. The same applies after folding by any symmetry. The verifier only uses the shortcut if the larger of the two outward centre bounds plus the outward value of $R(t_1)$ is at most $e$. This suffices since $R$ is increasing on $[0,1]$. Each remaining leaf is checked against the actual larger measure.

## 9. Two transfers from side 25

**Transfer lemma.** Suppose a measure $\mu$ gives every closed tilted unit square in $[0,a]^2$ a claim of at least $\theta$. Define its anchor map by $p(q)=(q(e_1),q(e_2))$, using the coordinate unit vectors. Let $D=[0,b]^2$ where

```math
k/2+1/\sqrt{2}\le b<a.
```

Suppose a measure $\nu$, invariant under the symmetries of the board of side $k$, dominates $\mu$ restricted to the selectors anchored in $D$. Then $\nu$ gives every closed tilted unit square in $[0,k]^2$ a claim of at least $\theta$.

**Proof.** Reflect the tile into a position with both centre coordinates at most $k/2$. A unit square has circumradius $1/\sqrt{2}$. The reflected tile is contained in $D$ and lies in the board of side $a$. Each selector claimed by this tile has its anchor in the coordinate bounding box of the tile by the two axis tests. Thus the part of $\mu$ on anchors in $D$ gives the reflected tile at least $\theta$. Domination gives the same bound under $\nu$. Symmetry carries it back to the original tile.

**Application.** Take $a=25$, $k=24$ or $26$, and $b=k/2+3/4$. The support in the lower left corner used for side 26 extends beyond the old middle axes. Consequently we first reconstruct all the old reflected copies before restricting the measure. Using only the original lower left table would lose some mass needed in the argument.

Write the old line measure as its horizontal part and the transpose of this part. First expand the horizontal rows under both middle-axis reflections **of side 25**, adding weights for coinciding rows. In units of $1/20$, a row is specified by $(h,l,r,f)$ with shift list $f=(f_+,f_-)$. For a board of length $s$ in those units the two reflections act by

```math
(h,l,r,f)\longmapsto (h,s-r,s-l,(f_-,f_+)),\qquad
(h,l,r,f)\longmapsto (s-h,l,r,(-f_-,-f_+)).
```

These follow by evaluating the transformed selector on the rays and using oddness for the second reflection. Retain rows with $h,l\le20b$, keeping whole intervals even if they extend past the cutoff. For each orbit under both reflections **of the new board**, assign the largest retained density in that orbit to every distinct member. Different intervals with partially overlapping interiors can contribute separately. This gives a symmetric horizontal measure dominating the required part. Adjoin its transpose with multiplicity. Apply the same maximum rule to the full symmetry orbits of points on the tenth grid. The upper limit on point indices is $5k+7$, since $10b=5k+7.5$.

The proof needs no assumption of exact periodicity. Repetition in the fitted table helps keep the new mass small. The function `transfer` computes each orbit maximum and counts its distinct images. For line orbits it accounts for the transpose by a factor of two.

## 10. Exact mass test

In each case write $A$ for the line mass numerator in units of $1/(20W)$ and $B$ for the point mass numerator in units of $1/E$. The final test is

```math
A 2^{26}+20 B < 20(k^2-9)(E\theta).
```

The factors are integers. Once the strict inequality holds, $k^2-9$ pairwise disjoint closed tilted unit squares in the open board would claim more mass than exists. Section 1 then gives all ten equalities. The argument uses no assumption about monotonicity of the deficiency.

## 11. How the rows enter Lean

Use units of $1/(20E)$, with $E=2^{26}W$. In a [selector row](../../../SquarePacking/Finite/NineDeletions/Selectors.lean#L23), interpolate the two endpoint selectors over $0\le u\le1$. This parametrizes the whole segment because the shift is independent of position. A segment of length $m/20$ with density $w/W$ has integer weight $2^{26}mw$. A point with mass $p/E$ has equal endpoint selectors and weight $20p$. Order segment endpoints by increasing coordinate and merge coincident rows by adding weights, including multiplicities on the axes. This gives total weight $2^{26}A+20B$ and target $20E\theta$.

The [corner restriction](../../../SquarePacking/Finite/NineDeletions/Selectors.lean#L91) keeps rows whose anchors meet the closed corner at some $0<u<1$. This includes points on the boundary. An interval touching the corner only at an endpoint contributes zero length. Keeping an extra row in the computation is harmless.

For each fixed reflection, [the row comparison](../../../SquarePacking/Finite/NineDeletions/Selectors.lean#L169) requires an injective assignment of the retained rows to target rows of at least the same weight. Reflection preserves length and may reverse the endpoints. The shift formulas in Section 9 agree on all rays, hence on every sector by linearity. Reflecting twice recovers the original row, so distinct merged rows keep distinct images under any one reflection. Different reflections may use the same target row because each tile needs only one reflection. Section 8 supplies the required weights by copying the corner, and Section 9 supplies them by taking orbit maxima.
