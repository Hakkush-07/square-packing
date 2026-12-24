# Lower bounds from a one-tile inequality

Write $s(n)$ for the infimum of the side lengths of squares containing $n$ unit squares with disjoint interiors. Rotations are unrestricted. For each row in `claims.csv`, put $B=k-d/G$, where $d$ is the column labelled `shorten`. The claim is $s(n)\ge B$. For $d=0$ the ordinary $k$ by $k$ grid, with $k^2-n$ cells omitted, also gives $s(n)\le k$.

## From a packing to a contradiction

If the tiles fit at some $b<B$, multiply their centre coordinates by $B/b$ about the lower left corner, keeping all sizes and angles. The distances from each centre to the four corresponding board edges increase. For each pair, separation of the two convex open interiors supplies a direction along which the difference of the projected centres is at least the sum of their two positive projected half-widths. After the change it is strictly larger. Hence the new **closed** tiles are pairwise disjoint and inside the board of side $B$.

We prove that every such tile receives charge at least $T$ in integer mass units, while any disjoint family receives at most $C=L+S$. The strict inequality $C<nT$ is checked by Python with unbounded integers and again in the C++ traversal. This excludes every $b<B$.

## The finite data

Set $m=kr$ and
$$
 X_i=iG/r-\begin{cases}
 0&2i<m,\\
 d/2&2i=m,\\
 d&2i>m.
 \end{cases}
$$
In physical coordinates the horizontal line at $X_i/G$ has density $r w_{ij}$ on $[X_j/G,X_{j+1}/G]$. Here $w_{ij}$ is the corresponding entry in `lines.txt`. Include its vertical transpose. All weights are nonnegative. Integration over disjoint closed tiles counts each length at most once. In particular
$$
 L=2\sum_{ij}\left\lceil r w_{ij}(X_{j+1}-X_j)/G\right\rceil
$$
bounds the combined line cost. The rounded terms are used only for the budget. The coverage test uses the actual lengths. When $d=0$ the cost is exactly twice the sum of the entries. `points.txt` has the single row $0,T$ with the two integers separated by a space. There are no point charges.

Each optional selector in `selectors.txt` contributes eight copies of its weight to $S$. Its definition and justification are below. Both midline reflections and transposition preserve the whole system of charges. By reflection one can put a centre in the lower left quarter. An angle can be reduced modulo a quarter turn to the range from $-45^\circ$ to $45^\circ$. Transposition reverses the sign of this reduced angle and preserves the quarter. It is enough to check
$$
 0\le t=\tan\theta\le 1,\qquad
 R(t)\le x,y\le B/2,\qquad
 R(t)=\frac{1+t}{2\sqrt{1+t^2}}.
$$

## Interpolation over the entire domain

Write $s=\sqrt{1+t^2}$. Relative to the centre, membership of $(u,v)$ in the tile is equivalent to $|u+tv|,|v-tu|\le s/2$. For now take $t>0$. At a horizontal line of height $h$, set $z=h-y$. The chord runs from $x-U(-z)$ to $x+U(z)$, where
$$
 U(z)=\min\left(\frac{s}{2}-zt,\frac{s/2+z}{t}\right).
$$
A reversed chord gives zero length. For a segment $[\ell,r']$, its intersection length is at least
$$
 \min(r',x+U(z))-\max(\ell,x-U(-z)).
$$
The signed expression is concave in the centre at fixed slope because it is a sum of minima of affine functions. For vertical lines interchange the coordinates and reverse the tilt.

A box has a slope interval $[a,b]$ and two centre intervals whose endpoints are affine functions of slope. There are three interpolation parameters, one for $t$ and one for the position in each centre interval at that $t$. The eight products of the parameters and their complements are nonnegative and sum to one. For each line segment we compute eight coefficients whose interpolation is at most the true charge everywhere in the box. Centre concavity reduces the task to the four pairs of centre endpoints.

For the moving endpoint $y=y_0+\beta t$ the two candidates in $U$ become
$$
 A=s/2+(y_0-h)t+\beta t^2,\qquad
 D=-\beta+(1/2+h-y_0)/t+\frac{t}{2(1+s)}.
$$

* $A''\le1/2+2\beta$. Its secant lowered by $\max(0,1/4+\beta)(b-a)^2/4$ is therefore a minorant. This follows by subtracting a quadratic with second derivative $\max(0,1/2+2\beta)$ before applying concavity.
* The last term of $D$ has decreasing derivative $1/(2s(1+s))$, so its secant is a minorant. For a nonnegative coefficient of $1/t$ take the tangent at $(a+b)/2$ when $a>0$, or at $b$ when $a=0$. For a negative coefficient take the secant of that negative reciprocal when $a>0$. If $a=0$ and a required coefficient is negative, omit the line.
* The minimum of the two affine minorants dominates the interpolation of the minima at their endpoints. Clipping against a fixed segment preserves the same lower interpolation inequality. Use the same rule with the opposite displacement for the other end.

The eight coefficients include the segment density. Any subset of the segments can be retained since each true payment is nonnegative. One common subset must be used at all eight corners. Its smallest corner sum is a lower bound. Line rows are factored into overlapping intervals of positive constant density. Each program reconstructs every elementary density and checks agreement with the input.

## Partition and subdivision

For the primary traversal, cut each centre axis at $1/2,B/2$ and all $X_i/G\pm1/2$ inside. Use slope endpoints $0,t_0,1/32,1/16,1/8,1/4,1/2,1$. For an integer side $t_0=1/64$. For a shortened board it is $1/128$ or $1/1024$ as fixed in the source. The program checks the first interval is no wider than any centre cell. On a centre interval $[p,q]$ and a slope interval with $b\le \min(1/16,q-p)$, add cuts at $p+t/2$ and $q-t/2$. These stay ordered. This aligns subdivisions with steep chord transitions as $t$ tends to zero.

At a wall $R$ is increasing. For small slopes a lower endpoint at $1/2$ can be raised to $1/2+ct$, using a downward bound $c$ on
$$
 \frac{R(b)-1/2}{b}=\frac{1-b/(1+s(b))}{2s(b)}.
$$
The ratio is decreasing because $t/(1+s(t))$ increases. A static lower endpoint at larger slopes can be raised to $R(a)$ rounded down. These operations remove no feasible position. The code checks the endpoint order at both slope ends, which suffices by affinity. Empty boxes may be discarded. Otherwise it accepts a sufficient lower bound or subdivides at one shared intermediate slope or centre rail. Rounding the chosen cut does not leave any gap since the two children use precisely the same cut. A depth limit, exhausted slope resolution or node limit without a proof fails the run.

For $t=0$, approximate the desired centre by centres at positive slopes, moving each coordinate inwards if needed. The limiting tile is closed. Every point outside it is outside all sufficiently late tiles, so the limiting line measure of the tile is at least the limsup of the preceding measures by the reverse Fatou inequality for a finite measure. The same holds for finitely many selectors since each qualification is closed. Thus the bound includes zero tilt.

## Optional directional selectors

A selector prescribes $q(v)$ for every direction. A tile earns the selector weight if its projection in each direction contains $q(v)$. A separating direction for two disjoint closed convex tiles has disjoint projected intervals. Thus at most one tile earns that weight, even if the scalars are not projections of one common point.

After the count, each row gives an integer weight and twelve scalars in units of $1/G$. They are the values at $z=-1,-7/20,-2/20,0,2/20,7/20$, first for $(1,z)$ and then for $(-z,1)$. At $z=1$ the first list ends at the initial ordinate of the second, and the second ends at the negative of the initial ordinate of the first. Interpolate linearly between successive knots and extend by signed homogeneity. Every seed is counted with multiplicity under the eight board symmetries. The image under $p\mapsto Ap+b$ uses $q(A^\mathsf{T}v)+b\cdot v$. The signed knot directions are permuted by these isometries.

For either list the half-width of the tile projection equals
$$
 \rho(z,t)=\frac{1+zt+|z-t|}{2\sqrt{1+t^2}}.
$$
For fixed $t$ the test is piecewise affine in $z$ with breaks at the knots and at $z=t$. Check all knots and that additional break. For a fixed knot each piece of the radius in $t$ is $(A+Bt)/(2s)$ with $A\ge0$. Its derivative has the sign of $B-At$, so the minimum on each piece is at an endpoint. At $t=z$ the radius is $s/2$, bounded below by $s(a)/2$. Use the extreme centre values on the entire box. For the variable break, interpolate $q$ and check the two slope endpoints with radius $s(a)/2$. Any knot inside the slope interval was already tested with a radius no greater than this. Between these tests both sides are affine once the worst centre bounds and radius are fixed. A certified selector is inherited once in descendants. Skipping uncertain or distant selectors is conservative.

## Integer arithmetic and the cross-check

The primary slope denominator is $2^{24}$. The square-root estimate is corrected by integer comparisons. Rounding down the squared radicand before taking the integer square root preserves its floor. The program uses a lower bound on $Gs$, with one added for an upper bound. Centre boxes round outwards, retained lengths round inwards, and signed lower quotients use floor division. After multiplying lengths in grid units by densities, comparison is against $GT$. The budget is checked separately in integer mass units.

For the released ranges $G\le10^9$, $k\le36$, $r\le20$, each half-board coordinate is at most $18G$ up to a rounding unit. The largest small-angle denominator is below $2(1.415)(2.415)G^2<2^{63}$. The products of a coordinate and slope denominator and the rail comparisons with knot gaps at most 13 fit signed 64 bits, using $13\cdot2^{24}\cdot38G<2^{63}$. Larger products, including the reciprocal numerator and scalar interpolation, use signed 128-bit arithmetic. A signed chord displacement is bounded in magnitude by $100G\cdot2^{24}$. Indeed the first cut caps positive reciprocal terms, and a negative term has coefficient of magnitude less than $38G$ and positive slope at least $2^{-24}$. The corresponding tangent is used only for nonnegative coefficients. Even summing twice that displacement times $20G$ over $2\cdot721\cdot720$ segments fits signed 128 bits. The C++ programs check input ranges and retain assertions.

The second implementation is for the unshortened line-only cases marked in the table. It uses integer bisection for square roots, slope denominator $40\cdot2^{18}$, slope endpoints $0,1/40,1/20,3/40,1/5,7/20,1/2,3/4,1$, moving bands on the initial intervals with upper endpoint at most $3/40$ and strictly smaller than $1/r$, a monotone stack for the density decomposition and a different common-subset choice. It also checks the node count of the complete binary forest. The two checkers implement the same geometric lemma. Their agreement is a computational cross-check. Formal verification and independent external review are separate questions.

For an integer side with selectors, the second implementation uses `src/selector_cross.cpp`. Python constructs the 24 signed knot directions and applies the eight symmetries independently to each seed. The C++ checker reads all the images, checks their contribution to the cost, and partitions the slope axis also at $1/10$, so the variable normal stays on one linear piece per interval. Thus the fixed-knot tests need endpoint slopes only. The count of root boxes is $(9+8m)c^2$, with $m$ the number of early slope intervals split into nine bands per cell and $c=(k-1)r/2$. Location filtering can only omit payment. There is no assumption that distinct seeds have distinct images.

For shortened boards the second implementation also uses the selector checker, with the entire transformed line mesh. The board in the symmetry translation has side $k-d/G$. Recompute the sorted cut set from all translated line heights displaced by half a unit, including $1/2$ and $B/2$. The slope denominator is $40\cdot 2^{19}$. The bound on knot interpolation now uses $13\cdot 40\cdot 2^{19}\cdot 22G < 2^{63}$ since these sides are at most 14 and the program checks the image coordinates. Add an initial slope cut $1/320$. Use the three bands on an early slope interval only for centre gaps strictly wider than its upper slope. The last early slope is $3/40$ at resolution 10 or 12 and $1/20$ at resolution 14. The code checks that the first centre gap is wider than this last early slope, and that every centre gap exceeds $1/320$. For each of the ten initial slope intervals let $e$ be the sum of the band counts (one or three) over the centre gaps on one axis. This slope interval gives $e^2$ roots. The other interpolation and selector tests are unchanged. Boards with no selectors have an empty image list.
