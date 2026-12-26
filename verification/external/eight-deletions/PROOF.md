# Packing 353, 392 and 433 freely rotated unit squares

**Hakan Karakuş · 24 December 2026 · Computer-assisted proof**

[Certificates and replay instructions](README.md) · [Lean proof](../../../SquarePacking/Finite/EightDeletions.lean) · [Result](../../../docs/finite-square-packing.md#eight-deletions-from-a-square-grid)

We use the finite covering argument of asa.jp [1], extending the side-22 implementation of Joost de Winter [2] to finer cells and shorter line segments. The proof below describes the reduction, the bounds used by the program and the changes to their justification. It uses the analytic estimates of [asa.jp, §5](https://github.com/asa20261224/squares-k2-minus-8/blob/c393827610a703c1f017c534c4a9905e49971070/PROOF.md) and [de Winter’s crossing lemma](https://github.com/JoostdeWinter/square-packing/blob/97b89e9a519832ac046898290b77a35e8565c92a/s476_proof/PROOF.md). The included code checks all three witnesses entirely with integer arithmetic. A successful run depends on the stated geometric inequalities and their implementation. Lean proves the packing deduction and the reflected mass formula. The box estimates and rounding analysis in Sections 3–5 justify the external geometric check.

## 1. Reduction and cost

Let $s(n)$ be the infimum of sides of squares containing $n$ unit squares with disjoint interiors. All rotations are allowed.

**Claim.** For $k\in\lbrace19,20,21\rbrace$ we have $s(k^2-8)=k$. In particular $s(n)=19$ for $353\le n\le361$, $s(n)=20$ for $392\le n\le400$ and $s(n)=21$ for $433\le n\le441$.

Let $B=(0,k)^2$. It suffices to find a nonnegative finite measure $\mu$ on $B$ such that

```math
\mu(B)<k^2-8,\qquad \mu(Q)\ge1\quad\text{for every closed unit square }Q\subset B.
```

If a packing existed in side $L<k$, dilate the entire packing by a factor strictly between $1$ and $k/L$ and center it in $B$. Inside each enlarged tile take the concentric closed unit tile in the same orientation. Each lies in the interior of its enlarged parent. Hence these closed tiles are disjoint even on their boundaries. This matters because $\mu$ charges lines. Their masses sum to at least $k^2-8$, which is impossible. Deleting eight grid cells gives the upper bound. Monotonicity gives the full intervals.

### Reflections and total mass

The files [cover_k19.txt](cover_k19.txt), [cover_k20.txt](cover_k20.txt) and [cover_k21.txt](cover_k21.txt) store quarter-board densities. The mesh has $q=48$ cells per unit length for side 19 and $q=24$ for sides 20 and 21. Divide each entry by $S=2^{32}$. Each row has $qk/2$ entries. The first $qk/2$ rows after the header give area densities $a_{ij}/S$ on cells of side $1/q$. The next $\lfloor k/2\rfloor$ rows give length densities $b_{Ij}/S$ on $x=I$ for $1\le I\le\lfloor k/2\rfloor$, constant on intervals of length $1/q$. Reflect across both midlines and transpose the lines for the second direction. The area table is symmetric under transposition. There is no point mass at crossings.

Let $A$ be the sum of all stored area entries, $R$ the sum of entries on lines $I<k/2$, and $M$ the sum on $I=k/2$ (zero for odd $k$). Segments on the central line at side 20 have four copies because reflection across the line fixes them. All other segments have eight. The [reflected mass](../../../SquarePacking/Finite/EightDeletions.lean#L37) is

```math
\mu(B)=\frac{4A+q(8R+4M)}{q^2 S}.
```

Each entry lies in $[0,8S]$. The comparisons use integer units of $1/(q^2 S)$.

| Side | $q^2 S$ | Total mass in table units | Gap below $(k^2-8)q^2 S$ |
| ---: | ---: | ---: | ---: |
| 19 | 9,895,604,649,984 | 3,493,142,014,025,008 | 6,427,419,344 |
| 20 | 2,473,901,162,496 | 969,767,858,077,376 | 1,397,621,056 |
| 21 | 2,473,901,162,496 | 1,071,195,987,314,708 | 3,216,046,060 |

The C loader and [Check.lean](Check.lean) use the reflected formula. [audit.py](audit.py) expands the full measure first.

### A necessary test on every interior line

Let $m_j$ be the mass on the vertical line $x=j$, equal by symmetry to the mass on $y=j$. Every measure of the above form covering all unit tiles satisfies

```math
k^2\le\mu(B)+2m_j,\qquad 1\le j\le k-1.
```

Take the $k^2$ upright grid squares as separate tests. Shift each by $\epsilon$ toward $x=j$ and by $\epsilon$ toward $y=j$, using the center of the original cell to choose the two signs. For $0<\epsilon<1/2$ each test square lies strictly inside $B$. They may overlap because the covering condition applies to one tile at a time.

As $\epsilon\downarrow0$, the sum of area terms tends to the full area mass. For each vertical integer line exactly one adjacent column crosses it, except at $j$, where both adjacent columns cross it. The intervals along the line tend to the standard unit intervals. The same count works horizontally. Thus in the limit the $k^2$ tests count every part of the measure once, with one extra copy each of $x=j$ and $y=j$.

In particular $\mu(B)<k^2-8$ requires every interior line to carry mass strictly greater than four. The initial crops for sides 19 and 20 had lightest lines of mass about $3.89133$ and $3.91144$. In the final tables these minima are $137595730587/34359738368\approx4.004562815$ and $51682350437/12884901888\approx4.011078306$, respectively. The diagnostic checks the full inequality on all three boards.

## 2. Domain checked

The verifier uses **twelfths of a tile** for lengths. Write $b=q/12$ for the number of density cells per coordinate unit. A cell has width $1/b$ in these coordinates, one quarter at side 19 and one half at sides 20 and 21. Let $(x,y)$ be the lower left corner of the bounding box. Write $u=\tan(\theta/2)$ and

```math
 C=12\frac{1-u^2}{1+u^2},\qquad S_\theta=12\frac{2u}{1+u^2}.
```

The counterclockwise vertices relative to $(x,y)$ are $(0,C),(S_\theta,0),(C+S_\theta,S_\theta),(C,C+S_\theta)$. Reflections move the center into the lower left quarter. Interchanging axes within this quarter and using the quarter-turn symmetry of a square allow $0\le\theta\le\pi/4$. This keeps **both** orders of the two coordinates in the search.

The center coordinates are at most $6k$. Each half-span is at least six, so the required starts lie in $[0,6(k-1)]^2$. The primary run uses $[0,P]^2$ with one interval per coordinate unit on each axis. The three sides use $P=108,120,132$, respectively. The 27 intervals in $u$ have width $1/64$ except for the last, which ends at $\lceil 2^{50}(\sqrt2-1)\rceil/2^{50}$. The code obtains this integer by squaring. This gives $27P^2$ initial boxes. A box may be skipped when the rounded-down lower bound on a center coordinate exceeds $6k$. For this test $C+S_\theta$ is nondecreasing up to $\pi/4$ and the two rounded components have total error less than five coordinate ticks. Only angles in the target domain need to be bounded.

On every other box the verifier either proves a strictly positive lower bound for $\mu(Q)-1$ or bisects an interval, retaining both children. It rejects unresolved boxes. The domain includes starts on the axes. In particular, the search also covers tilted squares touching the boundary of $[0,k]^2$. For the [Lean deduction](../../../SquarePacking/Finite/EightDeletions.lean#L125), we avoid any ambiguity about coincident edges by [slightly rotating each tile after enlargement](../../../SquarePacking/Finite/SevenDeletions/Tilt.lean#L79). Thus it suffices to check tilted squares on this closed board.

For the direct measure argument on the open board, the positive-angle estimates suffice. An upright closed tile strictly inside $B$ is approached by small rotations about its center. For every sufficiently small closed neighborhood of the tile these rotations are eventually contained in it. Finiteness and continuity of $\mu$ from above now give mass at least one for the upright tile, even when an edge coincides with a charged line.

## 3. Area term

In original tile units let $g$ be area density minus one. Since $Q$ has area one, the required excess is the area integral of $g$ plus the line contributions. In the code the area integral in twelfths is multiplied by $S$ and then by $2^{12}$, giving $144\cdot2^{44}$ ticks per unit of true mass. This conversion is unchanged in the finer grid. Line densities in the same coordinates have multiplier $12S$.

Use the horizontal primitive $`G(X,Y)=\int_0^X g(z,Y)\,dz`$. The area integral in coordinate units is $`\oint_{\partial Q}G\,dY`$. Each edge is split at every cell crossing. Between consecutive crossings the primitive is affine along that edge and its integral is obtained by the midpoint rule. The row prefix is the sum of the preceding stored density differences divided by $b$. The code forms it exactly using `TICK/SUBCELLS`. The offset inside the current cell still has denominator $2^{48}$.

For completeness let $c=\cos\theta$, $s=\sin\theta$ and parameterize each edge in the displayed order by $t\in[0,1]$. In tile units, set $`I_i=\int_0^1 g_i(t)\,dt`$ and $`K_i=\int_0^1t g_i(t)\,dt`$. Integrating the boundary velocity against the outward normal gives the translational derivatives

```math
 c(I_3-I_1)+s(I_2-I_4),\qquad
 s(I_3-I_1)+c(I_4-I_2).
```

The angular derivative is $\sum_i(a_i I_i-K_i)$ with $a=(s^2,sc,c^2,1-sc)$. Indeed the signed normal speed on edge $i$ is $a_i-t$. In twelfths the translation factors are multiplied by 12 and the angular ones by 144. These expressions apply along positive-angle motions by integration, since no edge is parallel to a cell boundary.

### Control of the change along a motion

Interpolate from the reference position to any tile in the box, linearly in $x,y,\theta$, with parameter $\lambda\in[0,1]$. Let $h_x,h_y,h_\theta$ bound the displacements. The derivative of $2\arctan u$ gives $h_\theta\le 2h_u/(1+u_-^2)$ as a usable upper estimate when $h_u$ bounds the distance from the reference $u$ and $u_-$ is the lower endpoint.

Fix one edge and one coordinate. Let $D$ be the absolute component of the reference edge vector. Suppose the moving coordinate differs from the rounded affine reference by at most $\epsilon+\lambda H$, and the crossing time used for its label differs from the true reference time by at most $\delta$. For a fixed boundary, at each $\lambda$ the changed labels occupy an interval adjacent to the reference crossing on just one side. This follows from monotonicity in $t$ with the same direction at both poses. Extending to the line before clipping to $[0,1]$ also handles crossings outside the segment. The changed length averaged in $\lambda$ is at most

```math
 \min\left(1,\frac{\epsilon+H/2}{D}+\delta\right).
```

This is the crossing argument of [2]. The bound applies with a maximum over the possible jumps on either side. On each side the stored charge is the larger of the direct jump and half of either possible diagonal jump, rounded up. The radii must be below one **fine** cell. Consequently at most one boundary per coordinate can intervene, and a diagonal change is paid for by both boundaries.

Let $J_i$ bound the integrated absolute change on edge $i$ by adding these products over boundaries. Let $A_i$ use the same products with the jump multiplied by an upper bound on $|a_i-t|$ on each eligible segment. The code takes the maximum of the weighted jumps separately. With $B_0=h_\theta\sum|I_i|$, bounds for the integrated variations of the three derivatives in tile units are

```math
\begin{aligned}
V_x&=(c+h_\theta)(J_1+J_3)+(s+h_\theta)(J_2+J_4)+B_0,\\
V_y&=(s+h_\theta)(J_1+J_3)+(c+h_\theta)(J_2+J_4)+B_0,\\
V_\theta&=\sum A_i+B_0.
\end{aligned}
```

Here trigonometric values refer to the center. The bound follows by adding and subtracting the new coefficient times the reference density. Each coefficient changes at rate at most one. In consistent coordinates an affine approximation with gradient $G_0$ therefore has lower bound $F_0+G_0\cdot\Delta-\sum V_j|\Delta_j|$. The verifier uses the integral of the reference **labels** both in the moments and in accounting for their change. This avoids a lower bound on the tilt in the area calculation.

## 4. Lines and the subdivision tests

Use tile units in the endpoint formulas of this section. For a vertical line $X=I$ write $d=I-x_0$ and let $\Phi_I$ be the cumulative line mass. The lower and upper ends of the chord, relative to $y_0$, are

```math
 \max(c-d\cot\theta,(d-s)\tan\theta),\qquad
 \min(c+d\tan\theta,s+c-(d-c)\cot\theta).
```

For a horizontal line use $d=I-y_0$. Relative to $x_0$, the left and right ends are

```math
 \max((c-d)\tan\theta,(d-c)\cot\theta),\qquad
 \min(s+d\cot\theta,s+c-(d-s)\tan\theta).
```

These follow by intersecting the four supporting half-planes. Outside the span, the physical contribution is zero. The cumulative densities are nondecreasing.

**First-order test.** Use §5.5 of [1]. A chord's mass is bounded below by the minimum of the differences of cumulative masses for the possible endpoint choices. For a line which may miss the tile one can also omit it, since its true contribution is nonnegative. In the branch keeping it, an inverted interval gives a nonpositive contribution where the line misses. The code bounds all potentially relevant choices, dropping this test if the first-order bounds are unavailable.

Each endpoint is expanded about the reference position. The error is bounded by one half of an angular second-derivative bound times $h_\theta^2$, plus a mixed-derivative bound times $h_\theta h_x$ or $h_\theta h_y$. The endpoint functions, derivative estimates and conversion to twelfths in `first_order` are unchanged from [2]. The only new changes inside `addend` are the cell spacing and the padding check. More explicitly, let $D_0$ be the density at the reference endpoint and $r$ bound its excursion. Integrate the density difference from $D_0$ in either direction to distance $r$, counting only its adverse sign for the endpoint in question. Take the larger loss. Each piece contributes at most the relevant jump times the smaller of $1/b$ and the distance still to be traversed, in twelfths. An endpoint excursion larger than four coordinate units disables the test. Before using this test, the code checks for space to traverse $4b$ neighboring cells in either direction, including padding for out-of-span extensions. The gradient is added to the area gradient **before** the absolute-value bound on motion.

**Paired test.** Use §5.4 of [1] to avoid singular endpoint derivatives near zero. For vertical lines pair the upper endpoint on $I+1$ with the lower endpoint on $I$. The continuations of the two parallel edges meet these lines at $w+u$ and $w$ respectively, where $w=y_0+c-(I-x_0)\cot\theta$. For horizontal lines pair the right endpoint on $I$ and the left endpoint on $I+1$ with $w=x_0+s-u+(I-y_0)\cot\theta$. In particular the offset $u$ becomes $12u$ in twelfths, or $3U$ coordinate ticks for $U=2^{50}u$. It does not change when the table is refined.

For example, putting $H=y_0+s+c$ and $t=\tan\theta$, the vertical pair has endpoints

```math
\begin{aligned}
e^-_I&=\max(\min(w,y_0+c),\min(y_0+(y_0-w)t^2,y_0+s)),\\
e^+_{I+1}&=\min(\max(w+u,y_0+s),\max(H-(w+u-H)t^2,y_0+c)).
\end{aligned}
```

On each line missing the tile the two endpoints for that same line coincide, giving zero contribution. Reindexing the finite sum of endpoint differences gives the sum of paired differences. End contributions of lines outside the possible range are omitted as in [1]. Substitution of outward bounds gives an upper envelope `Lo` for the subtracted endpoint and a lower envelope `Hi` for the added endpoint. In the middle range the active increasing branches have slope one in $w$. The minimum is attained at a range boundary, an endpoint formula switch or a knot of the composed cumulative densities. Before that range the added function is nondecreasing and the subtracted function nonincreasing. Beyond it the opposite monotonicities hold. The code tests both neighboring integer ticks at the nonintegral switch. In `pairmin` both lists of knots advance by $1/b$, including the shifted list for the added endpoint. The line bound is added to the area bound with its variation allowance. Either strictly positive box test suffices.

## 5. Changes of scale and rounding

This section supplements [1, §5.6] and [2]. The [side-22 sources](https://github.com/JoostdeWinter/square-packing/tree/97b89e9a519832ac046898290b77a35e8565c92a/s476_proof/src) give the original grid spacing for comparison. The signed traps must be enabled. The code uses arithmetic right shifts on negative signed integers and signed 128-bit products. The original runs used GCC 14.2.0 on x86-64 Linux. The shared checker reproduced their counts and margins with GCC 15.2.0 on macOS.

| Quantity | Units or rule |
|---|---|
| Positions and vertex components | $2^{-48}$ of one twelfth |
| Cell width | `STEP` $=2^{48}/b$ position ticks |
| Half-angle tangent, angle and edge parameter | $2^{-50},2^{-52},2^{-58}$ respectively |
| Table entries | $2^{-32}$ in tile units |
| Board mass denominator | $q^2 2^{32}$ |
| Box mass tick | $1/(144\cdot 2^{44})$ in tile units |

The boards span 912, 480 and 504 fine cells, respectively. These correspond to 228, 240 and 252 coordinate units. In the area and line primitives the code sums complete cells with the multiplier `TICK/SUBCELLS`. A partial cell uses the displacement in position ticks with the original slope. For lines the slope multiplier remains 12. The factors 12 and 144 and the trigonometric formulas for a unit tile consequently still apply.

### Reference traversal

Let $T=2^{58}$, let $D$ be a positive edge component in position ticks and put $h=2^{48}/b$. The cell width $h$, crossing time error bound $\tau$ and proximity padding $4\tau$ vary with the mesh.

| Sides | $h$ | Crossings per coordinate per edge, at most | $\tau$ in time ticks | Padding | Endpoint clearance in cells |
| --- | ---: | ---: | ---: | ---: | ---: |
| 19 | $2^{46}$ | 49 | 64 | 256 | 16 |
| 20, 21 | $2^{47}$ | 25 | 32 | 128 | 8 |

The step between crossings is $\lfloor hT/D\rfloor$. The first crossing at distance $d\le h$ has time $\lfloor dT/D\rfloor$. In the unsaturated path the product using the rounded step undershoots by at most one, and the exact comparison restores that unit if necessary. Otherwise the initial division is done directly. Subsequent steps round down. Each edge spans at most $q$ cells per coordinate, so at most $q+1$ crossings contribute less than $\tau$ ticks of total error. A step capped at $8T$ cannot be needed as a full step inside the parameter interval. The code then tests initial proximity to either line from its distance.

Vertex errors are at most four position ticks, as in [1]. From the vertex velocities $(0,-S_\theta),(C,0),(C-S_\theta,C),(-S_\theta,C-S_\theta)$, each edge uses the componentwise maxima at its ends with the angle-motion allowance from [2]. The stored radius $r$ includes at least 16 position ticks beyond the displacement bound. The test requires both global radii strictly below $h$. Label time error contributes at most $\tau\cdot12/1024<1$ position tick. The extra 16 ticks thus cover both the rounded vertices and this time error. The change from the reference label to the actual label cannot skip a cell.

The proximity allowance for an unsaturated step is $\lfloor r\lfloor hT/D\rfloor/h\rfloor+4\tau$. The two downward roundings together lose less than two ticks, since $r<h$. Half this allowance rounded up, capped at $T$, dominates the integrated crossing length in Section 3, including the four position ticks and $\tau$ time ticks. For a saturated step the ratio uses direct division with the same added allowance. Boundary eligibility uses the same or larger padding. Angular weights use the maximum endpoint distance in units of $1/256$, with $3+\lfloor256h_\theta\rfloor$ extra units and a cap of 256 as in [2]. This covers the fractional parts in the time endpoints, the angular width and the rounded center coefficient. The crossing and angular terms round upwards in the variation bound.

### Absolute error allowance

The primary run subtracts $512\cdot2^{12}=2097152$ mass ticks per bound. The following loose estimates explain why the smaller cells do not exhaust this allowance. They use the error estimates for the unchanged endpoint formulas in [1] and [2]. Distances here are in old coordinate units. The density difference from one has magnitude at most $2^{35}$ in stored units. A line has magnitude at most $12\cdot2^{35}$ in the coordinate convention.

* Replacing all four vertices by their rounded versions moves every point of the reference tile by at most $`4\sqrt 2\,2^{-48}`$. Bounding the symmetric difference by the two outer boundary strips of this width and multiplying by $2^{35}2^{12}$ costs fewer than 512 ticks.
* Each edge has at most $J=2(q+1)$ crossings counting both coordinates. At each crossing the reference primitive can use the wrong cell label for a time interval of length at most $\tau/T$. Write $W=12k+2$ for the board width with a two-unit allowance. Bounding the difference of primitives by $2W\cdot2^{35}$ gives a total cost of at most $4J(\tau/T)\cdot12\cdot 2W\cdot2^{35}\cdot2^{12}$ ticks. This is 67,620 ticks at side 19 and at most 19,050 ticks at sides 20 and 21. In an unchanged cell the primitive is affine.
* Midpoint positions are in error by at most two coordinate ticks. The primitive uses an exact prefix of complete cells and one downward shift for its partial cell, costing less than one mass tick in primitive units. Integrating over the four edges gives a cost less than $48(1+2\cdot 2^{-48}2^{35}2^{12})$. The shifts in the final edge products and the rounded edge components together keep this part below 2,048 ticks. In particular the error from a component is at most $2\cdot2^{-48}$ times the primitive bound per edge.
* For the area gradient the first-moment primitive $t^2/2$ loses less than $1/T$ per endpoint, on at most 99 segments per edge. Even $4\cdot198\cdot 2^{35}\cdot144\cdot2^{12}/T$ is below 56 ticks per radian. The label changes themselves are paid through $J_i,A_i$. The shifts retaining 20 fractional bits in $I_i,K_i$ cost less than $2^{-20}$ in stored units each. The angle coefficient error in a product is bounded by $(48+1+2^{-44})/(144\cdot2^{48})$, as in [2]. These allowances fit within 1,024 ticks after multiplication by the box half widths, which are below one coordinate unit and one radian.
* Line endpoints and their derivative coefficients use the same scales as [1, §5.6]. The bound on the cumulative density's slope is unchanged. Thus an endpoint error of eight position ticks costs at most $8\cdot 2^{-48}\cdot12\cdot2^{35}\cdot 2^{12}=48$ mass ticks per endpoint. The rounded endpoint derivative errors have the original extra remainder allowance. The additional knots in `pairmin` are exact multiples of $2^{48}/b$ or translates by an integer number of ticks. The other switch, with its two integer neighbors, is unchanged. The endpoint, coefficient, switch and final rounding budgets of §5.6 together fit within 1,024 ticks.

The sums are below 74,000 ticks for side 19 and 26,000 ticks for sides 20 and 21. Both fit inside the primary allowance. The alternate run increases the subtraction to $8192\cdot2^{12}$. The program's reported least accepted bound is **after** subtraction. It is a bound for a box and need not approximate the actual minimum of the measure.

## 6. Completed runs and conclusion

[audit.py](audit.py) pins the SHA-256 digest of each input.

| Side | Run | Initial boxes | Splits | First-order leaves | Paired leaves | Outside quarter | Unresolved |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 19 | Primary | 314,928 | 99,257,674 | 89,965,698 | 9,523,917 | 82,987 | 0 |
| 19 | Alternate | 361,584 | 97,247,423 | 88,500,343 | 8,982,286 | 126,378 | 0 |
| 20 | Primary | 388,800 | 56,503,724 | 49,333,128 | 7,462,440 | 96,956 | 0 |
| 20 | Alternate | 446,400 | 55,056,824 | 48,215,379 | 7,226,345 | 61,500 | 0 |
| 21 | Primary | 470,448 | 55,392,922 | 47,456,273 | 8,249,429 | 157,668 | 0 |
| 21 | Alternate | 540,144 | 53,935,109 | 46,228,215 | 8,129,840 | 117,198 | 0 |

In each row the initial count plus splits equals the sum of both accepted counts and the excluded leaves. A nonpositive estimate forces further subdivision or rejection. The [replay summary](README.md#replay) lists the number of bounds evaluated and the least accepted margins after rounding deductions.

The alternate run still uses $P$ position intervals per axis. Their endpoints in position ticks are $\lfloor D\cdot2^{48}i/P\rfloor$ for $0\le i\le P$. The 31 angular intervals have endpoints $\lfloor U_{\max}i/31\rfloor$ for $0\le i\le31$. Consecutive intervals share their rounded endpoint.

| Side | Required starts | Primary endpoint $P$ | Alternate endpoint $D$ |
| ---: | ---: | ---: | ---: |
| 19 | $[0,108]$ | 108 | 109 |
| 20 | $[0,114]$ | 120 | 115 |
| 21 | $[0,120]$ | 132 | 126 |

The relative angular weight in the splitting heuristic changes from 2 to 1.5 with integer truncation. The larger arithmetic allowance is described above. The two runs use the same geometric estimates.

The completed subdivisions give mass at least one for every positive-angle square in the reduced domain. Section 2 gives the remaining orientations. Section 1 now proves all three equalities.

### The upright limit

The [integer diagnostic](audit.py) also gives a separate estimate as the tilt tends to zero. For the side-19 table, every sequence of feasible tiles $Q_n$ in the reduced domain with positive tilt tending to zero satisfies

```math
\liminf_{n\to\infty}\mu(Q_n)\ge 1+\frac{73120705}{9895604649984}.
```

Work in tile units. Take a subsequence along which the mass tends to its lower limit and the bounding-box starts converge to $(x,y)\in[0,9]^2$. The area part tends to the integral on the upright tile because the density is bounded. If $x$ is nonintegral, the vertical contribution tends to the full integral on the line $\lceil x\rceil$ from $y$ to $y+1$. At $x=0$ only line 1 can contribute in the limit, and its full interval contributes. The horizontal rule is analogous.

If $x=I$ is a positive integer, let $x_n$ be the actual start and write $s_n=\sin\theta_n$, $c_n=\cos\theta_n$. At relative height $0<v<1$ away from the two ends, the long edges have horizontal positions

```math
x_n+s_n-\frac{s_n}{c_n}v
\quad\text{and}\quad
x_n+s_n-\frac{s_n}{c_n}v+\frac{1}{c_n}.
```

Take a further subsequence along which $(I-x_n)/s_n$ converges in the extended reals. Since $(1/c_n-1)/s_n\to0$, at almost every height exactly one of $I,I+1$ is included in the limit. Going upwards, the interval on line $I+1$ comes first and the interval on $I$ second. The switch can be at either end. Bounded convergence applies to the line densities $b_i$, so the vertical contribution is at least

```math
\min_{y\le z\le y+1}
\left(\int_y^z b_{I+1}(t)\,dt+\int_z^{y+1} b_I(t)\,dt\right).
```

The horizontal order is reversed from left to right. Taking the two minima separately gives a valid lower bound even if the minimizing switches cannot occur together.

It suffices to test starts on the mesh.

1. Within an open mesh cell of starts, each area overlap is a product of two affine lengths. The ordinary line contributions are affine in the tangential coordinate. The total is affine in each coordinate separately, so its infimum occurs at a corner limit.
2. On an integer vertical edge, let $y$ range between consecutive mesh knots. The minimum over $z$ only needs the two moving endpoints and the fixed interior knots, since the objective is piecewise linear in $z$. Each candidate is affine in $y$ there. Their minimum is concave. The area and ordinary horizontal contributions are affine, so a lower bound follows from the ends of the edge. The horizontal argument is identical with the coordinates exchanged.
3. At an integer coordinate the switch choices include the full-line contribution from either adjacent interval. At a wall the only adjacent choice is the inside line. Taking the knot minima therefore preserves the lower bound.

The code computes the minimum at a switch from prefix sums of differences between consecutive line arrays. For side 19 there are $(9\cdot48+1)^2=187489$ starts. The least excess in the diagnostic occurs at $(3,7)$, giving the displayed bound. The same test checks 52,441 locations at side 20 and 58,081 at side 21. The continuous subdivisions also cover arbitrarily small positive tilts and are independent of this argument.

### Rational checks

[audit.py](audit.py) clips polygons to cells and sums exact chord lengths for six selected rational placements at each of sides 19 and 20, and three at side 21. With [probe.c](probe.c) it compares exact values against both box tests at 160 further placements at side 19 and 384 per board at sides 20 and 21.

The examples below illustrate why it matters to test the entire domain after the board mass first falls below the target. Only the final tables are included.

- **Side 19.** At bounding-box start $(8/3,32/35)$ in tile units and $u=4/21$, the rotation has $(\cos\theta,\sin\theta)=(425/457,168/457)$. An intermediate table weighed $352.9990868079$ but gave this square only about $0.9980186794$. The final table gives the exact mass below.

```math
\frac{3013165656318426012231427}{3012713171840007143424000}\approx1.000150191689.
```
- **Side 20.** At start $(7/10,18/5)$ and $u=1/3$, the rotation has $(\cos\theta,\sin\theta)=(4/5,3/5)$. An intermediate table gave weight about $0.99915053$. The final weight is $29687205799235/29686813949952\approx1.00001320$.
- **Side 21.** At start $(6.89620095571649,2.45610294364167)$ and $u=0.11954940302698$, an intermediate fit gave weight about $0.9996958641$. The final table gives approximately $1.0000500095$.

## 7. Discovery and provenance

**Side 21.** The initial table came from cropping de Winter's side-22 witness to side 21 and reflecting. We optimized the area and line weights together. A quadratic penalty on changes to the current field stabilized the iterative addition of underweight poses. The search used an interior-point solver, floating-point geometry, local minimizations, limiting cases and diagnostic subdivisions. The coarse-grid search stayed above the required cost once many tilted constraints were included. This is not an impossibility result for that grid.

For the successful search we split each segment of an integer line into two. In each coordinate we also bisected the first and last original area cells in each unit interval. The resulting nonuniform partition can be stored on the uniform $1/24$ grid by repeating values. Many other coarse-cell boundaries remain entirely unchanged. After reoptimization the interval search identified a few remaining problematic regions. The final fit addressed them and used a new frozen table. All proof inputs are the resulting integers. Reproducing the floating-point search is unnecessary to verify the upper bound on the number of tiles.

**Side 20.** We took the first 240 cells in each coordinate of the side-21 quarter board and reflected the resulting field about the midlines at 10. This crop weighed about $392.2135700971$. We first tied some adjacent area cells together as in the side-21 search, then allowed all $240\cdot241/2=28920$ area densities up to transposition and all $10\cdot240=2400$ line densities to vary independently. After local optimization and diagnostic subdivisions, we checked the final integer table from scratch. Verification of side 20 needs neither prior table.

**Side 19.** The first 228 cells in each coordinate of the side-20 quarter board and its first nine half-lines give a starting measure of mass $353.0343723665$ after reflection. A nearly upright tile at $(9,9)$ had limiting mass around $0.98693$. Refining the spacing from $1/24$ to $1/48$ allowed finer adjustments to the line densities and the neighboring area cells. Optimization multipliers helped identify which groups of equal weights to split. The last search used 42,551 independent area weights and 4,104 line weights. The certificate stores repeated entries explicitly. Checking it requires only the final integers.

This is AI-assisted work prepared for review. The method descends from area-and-line measures of Poojan Vachharajani. The two upstream works below provide the proofs and source code used by this adaptation. The MIT notices are bundled.

1. asa.jp, [issue 1399](https://github.com/jlevy/squares/issues/1399), [proof including sections 2, 3.1, 5](https://github.com/asa20261224/squares-k2-minus-8/blob/c393827610a703c1f017c534c4a9905e49971070/PROOF.md). The base result covers $k\ge24$.
2. Joost de Winter, [issue 1416](https://github.com/jlevy/squares/issues/1416), [side-22 source](https://github.com/JoostdeWinter/square-packing/tree/97b89e9a519832ac046898290b77a35e8565c92a/s476_proof) and [integrated crossing bound](https://github.com/JoostdeWinter/square-packing/blob/97b89e9a519832ac046898290b77a35e8565c92a/s476_proof/PROOF.md). The implementations here adapt `src/cover.h` and `src/search.c` from this revision.
3. Tessera, [issue 1405](https://github.com/jlevy/squares/issues/1405), the separate side-23 witness. Only the joint range uses this result.
4. Joost de Winter, [issue 1330](https://github.com/jlevy/squares/issues/1330), earlier lower bounds of 18.971 for 353 squares, 19.975 for 392 squares and 20.974 for 433 squares.
