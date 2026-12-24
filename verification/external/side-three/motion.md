# Two moving points at a corner

[`MotionTest`](../../../SquarePacking/CubePacking/SideThree/Motion.lean) asks whether one closed unit cube always contains at least one of two points moving along adjacent paths. Lean uses this statement as a hypothesis. The argument below separates the orientations into two overlapping ranges. [`moving.cpp`](motion/moving.cpp) checks the range with second largest vertical component at least $0.05$. The near-horizontal range has a direct proof below. Lean proves the [change of coordinates](../../../SquarePacking/CubePacking/SideThree/LocalFrame.lean#L144). [Real inequalities](near.py) check the near-horizontal estimates. [Tilted reductions](tilted.py) cover the cuts used by the interval search. [Lean](../../../SquarePacking/CubePacking/Seventeen/Paths.lean) combines the two domains.

## From the Lean statement to coordinates

Fix distinct directions $i,j$ in `Moves`. Subtract the container centre, multiply each coordinate by the sign of `cornerAt s v`, and read the coordinates in the order `third i j`, `j`, `i` after applying `permute s`. Subtract $0.5$ from each of the first two coordinates. In this system the cube has centre $(u,v,z)$ and orthogonal matrix $R$ with rows $X,Y,Z$. Its columns are the cube axes. Write $d_L=1-\sum_f |L_f|/2$ for a row $L$. Containment against the two outer walls, `Large` and the axial centre bound give

```math
-0.1\le u\le d_X,\qquad -0.1\le v\le d_Y,\qquad |z|\le 0.5.
```

By [`location`](../../../SquarePacking/CubePacking/SideThree/Representatives.lean) the cube contains $(0.1,0.1,0.5)$. Flipping direction $i$ puts the entire square $[0,0.275]^2$ at height $-0.5$ in the opposite [`patch`](../../../SquarePacking/CubePacking/SideThree/Marks.lean), so the cube misses it. The two paths in `Moves` become

```math
U=(h,k,0.5),\qquad V=(k,0,0.5+h),\qquad
0\le h\le 0.1,\qquad k=0.08+0.2h.
```

Suppose both points are missed at the same $h$. All violations are strict because the cube is closed. Sign and permute its columns so $Z_0\ge Z_1\ge Z_2\ge0$. All decimals below are exact.

## The interval check for $Z_1\ge 0.05$

### Finding violated faces

At height $z$, a point lies in the cube if each absolute horizontal offset from the centre is bounded either by the corresponding $d_L$ or by $0.295$. For two margin bounds use [`inside_inner`](../../../SquarePacking/CubePacking/Geometry/MatrixBounds.lean). For one margin use [`inside_rectangle`](../../../SquarePacking/CubePacking/Geometry/DiskBounds.lean) after permuting rows. For two small offsets use the inscribed ball, since $2(0.295)^2<0.25$.

This covers the horizontal positions of $U,V$. Moving up from height $z$ can only violate an upper face. Denote the corresponding column indices by $f_U,f_V$ (`i` and `k` in the code). Both vertical components are positive. The projection for $U$ has slope $X_{f_U}+0.2Y_{f_U}<0$ because its endpoint at $h=0.1$ lies in the cube.

Take $p_0=0.275$ for $u\ge0$ and $0.17$ for $u<0$, and likewise $q_0$ for $v$. Use the five bottom points $(p,q,-0.5)$ with

```math
(p,q)\in\lbrace(p_0,q_0),(0.1,0.1),(0.02,0.02),(p_0,0.02),(0.02,q_0)\rbrace.
```

At height $z$ the whole horizontal square of radius $0.02$ in each coordinate about $(p,q)$ is inside. For $u\ge0$, offsets to the left are at most $u$ and those to the right at most $0.295$. For $u<0$ they are at most $0.17+0.02+0.1$. The same holds for $v$. Thus each bottom point violates some lower face $j$ whose slack at height $z$ is at least $0.02(|X_j|+|Y_j|)$. The descent is at most one, so $Z_j>0.02\sqrt{1-Z_j^2}$ and hence $Z_j>0.019$.

### Removing the centre height

Pair each missed upper point $(s,t,0.5+\delta)$ and its face $f$ with the **same** lower face $j$ for a given bottom point. Write $G=pX_j+qY_j$. The violations are

```math
\begin{aligned}
X_f(s-u)+Y_f(t-v)+Z_f(0.5+\delta-z)&>0.5,\\
G-X_ju-Y_jv+Z_j(-0.5-z)&<-0.5.
\end{aligned}
```

Multiply the upper violation by $Z_j$ and subtract $Z_f$ times the lower projection inequality. Cancelling $z$ gives

```math
\begin{aligned}
0 < {}& Z_f Z_j-(Z_f+Z_j)/2\\
&+(Z_fX_j-Z_jX_f)u+(Z_fY_j-Z_jY_f)v\\
&+Z_j(X_fs+Y_ft+Z_f\delta)-Z_fG.
\end{aligned}
```

If $f=j$, divide by $Z_f$ to get $Z_f-1+X_fs+Y_ft+Z_f\delta-G>0$. Otherwise the two centre coefficients are $\epsilon Y_o,-\epsilon X_o$ for the remaining column $o$, with $\epsilon=\det R$ when $j-f=1\bmod 3$ and $-\det R$ otherwise. This is `VerticalFrame::common` in the [shared code](common/vertical.hpp). Both cuts are affine in $h$.

A further cut helps when a violated face is nearly vertical. Use $(L,H,\ell,\delta)=(X,Y,h,0)$ for $U$ and $(Y,X,0,h)$ for $V$, so the horizontal coordinates are $(\ell,k)$ in that order. Write $c_L,c_H$ for the corresponding centre coordinates. If $B=-L_f>0.94$, the vector $(k-c_H,0.5+\delta-z)$ lies outside the parallelogram spanned by $(H_m,Z_m)$ for $m\ne f$ with coefficients in $[-0.5,0.5]$. Indeed orthogonality would otherwise bound the offending projection by

```math
B\left(c_L-\ell+\tfrac12\sum_{m\ne f}|L_m|\right)
\le B(1-B/2)\le 0.5.
```

The absolute determinant of the spanning vectors is $B$. Hence some edge normal $(P,Q)=\pm(Z_m,-H_m)$ satisfies $P(k-c_H)+Q(0.5+\delta-z)>B/2$. Necessarily $Q>0$ since $|k-c_H|\le0.42$ and $0.5+\delta-z\ge0$. Eliminating $z$ against the same lower violation gives the `projection` cut

```math
0< Z_j(L_f/2+Q/2+Pk+Q\delta)
 +Q(Z_j/2-0.5-G)+Q(X_ju+Y_jv)-Z_jPc_H.
```

### Coverage and arithmetic

Write $c=\cos\alpha$, $s=\sin\alpha$, $A=\pm\cos\beta$, $B=\pm\sin\beta$, $D=\cos\gamma$, $F=\sin\gamma$ and $e=\det R$. For first-quadrant angles the [shared orientation formulas](common/vertical.hpp) give

```math
\begin{aligned}
Z&=(c,sD,sF),\\
X&=(sA,-cAD-eBF,-cAF+eBD),\\
Y&=(sB,-cBD+eAF,-cBF-eAD).
\end{aligned}
```

This covers every frame by rotating or reflecting the basis $(s,-cD,-cF),(0,-F,D)$ of $Z^\perp$. Since $c\ge1/\sqrt3$ and $D\ge F$, the half-angle tangents lie in $[0,0.52],[0,1],[0,0.415]$. `visit` covers all eight sign choices and bisects these intervals cyclically with shared endpoints. An unresolved indivisible box causes failure.

`ruled_out` skips boxes wholly outside the required ordering or range. It tries every upper face pair allowed by the slope test and splits both centre intervals at zero, using upper bounds on $d_X,d_Y$ capped at $0.5$. For each bottom point `possible` tries all eligible lower faces. It cuts the current $h$ interval by both paired inequalities and, when $L_f<-0.94$ throughout, takes the hull over eligible projected edges. It takes the hull over lower faces before the next bottom point. Each hull can only enlarge the surviving set. Since $h\ge0$, replacing the constant and slope by their upper bounds and requiring nonnegativity preserves every possible violation.

The grid scale is $S=10^8$. Products round outwards, and the half-angle formulas $2r/(1+r^2)$ and $(1-r^2)/(1+r^2)$ are monotone on $[0,1]$. For an arithmetic bound, the frame intervals satisfy $|X_f|,|Y_f|\le2$, $|Z_f|\le1$ even before subdivision. Thus $|G|\le1.1$, $|P|\le1$, $|Q|\le2$ and $|u|,|v|\le0.5$. Substitution in the cuts bounds all interval operands and partial sums by $20$ in absolute value, including rounding. The signed 64-bit products with rounding adjustment are bounded by $400S^2+S<2^{63}$. Trigonometric numerators scaled once more by $S$ and exact rational endpoint comparisons in `Range::cut` use 128-bit intermediates.

## The near-horizontal proof for $Z_1\le 0.05$

Move the most vertical column to the last position and write

```math
R=\begin{pmatrix} A&a&r\\ b&B&t\\ -p&-q&C\end{pmatrix},
\qquad P=\max(|p|,|q|)\le0.05,\qquad C>0.
```

Choose the larger absolute first-row entry of the first two columns for $A$ and sign those columns to make $A,B$ positive. Row and column norms give $A,B\ge0.70$, $|a|,|b|\le0.71$, $r^2+t^2=p^2+q^2$ and $1-C\le1.002P^2$.

### Side face estimates

For $0\le\xi,\eta\le0.16$, $-0.5\le w\le0.6$, the first two projections of $(\xi,\eta,w)$ relative to the centre are at most $0.5$. Indeed $1-B=(b^2+t^2)/(1+B)\le0.42|b|+1.18P^2$, so $v\le0.5-0.29|b|+0.6P^2$. Even weakening $u,v\ge-0.1$ to $-0.13$, the first projection is bounded by $0.29\sqrt2+0.055$ if $b\ge0$, and otherwise by

```math
0.29(1-b^2/2)+|b|(0.5-0.29|b|+0.6P^2)+0.055<0.5.
```

Interchanging the first two rows and columns gives the second bound. Define the excess below the first lower face by $L_x=A(u-\xi)+b(v-\eta)+p(w-z)-0.5$. The wall bound $Au\le0.5-A(|a|+|r|)/2$ and identities $Aa+Bb=-pq$, $Ar+bt=Cp$ give

```math
L_x\le -A\xi + b(v-\eta)-B|b|/2+|bt|/2
 +|pq|/2-C|p|/2+p(w-z).
```

The three terms starting at $b(v-\eta)$ sum to at most $b(1.18P^2-0.08b-\eta)\le4.36P^4$ for $b\ge0$ by the wall bound on $v$. For $b<0$ they sum to at most $|b|(0.13+\eta-0.35+0.036)$. Hence

```math
\begin{aligned}
L_x&\le -A\xi+0.54P^2+p(w-z)-|p|/2,\\
L_x&\le -A\xi-0.075|b|+|pq|/2-C|p|/2+p(w-z)
\quad (0.08\le\eta\le0.1).
\end{aligned}
```

Use the same estimates for $L_y$ by interchanging axes.

### Locating the two violations

At $(0.1,0.1,-0.5)$ the first estimate gives both side tests, so the third projection is below $-0.5$. Thus $Cz>-0.8P$ since $|r|+|t|\le2P$. At $U$ the second side test holds. If the third projection exceeds $0.5$ then $Cz<P$. Otherwise $L_x(U)>0$, so the sharper bound gives $p>0$ and $z<|q|/2+(1-C)/2$. Here and below the third projection cannot fail on the opposite side since the horizontal contribution has magnitude at most $P$. These bounds imply $P>0$, $|z|\le1.01P$ and $H=-z\le0.803P$.

Test the bottom point with $\xi=0.16$ if $r\ge0$ and $3P^2$ otherwise, choosing $\eta$ similarly from $t$. The first estimate again gives both side tests. Its lower violation gives, with $x_+=\max(x,0)$,

```math
\begin{aligned}
T&=(1-C)/2+ru+tv-CH\\
&>1-C+0.16(r_++t_+)-3P^2(|r|+|t|)\\
&\ge0.2P^2+0.16(r_++t_+).
\end{aligned}
```

The upper test is $r\xi+t\eta+C(w-0.5)\le T$, so $U$ passes it. Now $L_x(U)>0$ implies $p>0$ and $Ah+0.075|b|<1.33Pp$. Thus $|b|\le18Pp$, $r=(Cp-bt)/A>0.93p$, $A>0.997$, $h<1.34Pp$ and $k<0.081$. The upper test holds at $V$ too since $kr+Ch\le0.081r+0.067p<0.16r$. Its first side test holds, so $L_y(V)>0$. As $H+h+p/2+(1-C)/2<1.4P$, the sharper estimate gives $q>0$, $|a|\le19Pq$, $t>0.92q$ and $B>0.997$. Both strict side violations now give $u,v>0.5-0.42\cdot19P^2-P(0.5+0.87P)>0.45$.

### Incompatible bounds on the centre height

Put $D=H+(1-C)/2$. Using $r>0$ in the wall bound gives

```math
L_x\le -A\xi+p(D+w-0.5)-M_x(\eta),\qquad
M_x(\eta)=A|a|/2-b(v-\eta+t/2)
```

and likewise for $M_y$. If $b<0$, then $M_x(k)\ge0.36|b|$, so $|b|\le2.5P^2$ since $D+h\le0.9P$. Likewise for $a<0$. The identity $Aa+Bb=-pq$ then bounds both magnitudes by $2.6P^2$ regardless of sign. Column norms and $Ar+bt=Cp$, $ar+Bt=Cq$ give $1-A,1-B\le0.51P^2$ and $|r-p|,|t-q|\le6P^3$.

At $(0.275,0.275,-0.5)$ both side tests hold by $0.45<u,v\le0.5$. Its lower violation and $u\le0.5-r/2+(1-A)/2$ with the analogous bound on $v$ give

```math
CD<(u-0.275)r+(v-0.275)t-(1-C)^2/2
\le0.225(r+t)-(r^2+t^2)/2+0.51P^3.
```

First $D<0.452P$. Since $r^2+t^2\ge P^2$, the cubic error is at most $(0.225\cdot12+0.51+0.452\cdot1.002)P^3<0.20P^2$. Hence

```math
D<0.225(p+q)-0.30P^2.
```

For $b\ge0$, $A|a|=Bb+pq$ and the wall bound on $v$ give $M_x(k)\ge pq/2+b(k+B-1+b/2)\ge pq/2$. Also $L_y(V)>0$ implies

```math
v+t/2>0.5-0.42|a|-q(h+H)-|q-t|/2>0.5-2.2P^2,
```

so $v-k+t/2>0.412$. For $b<0$ this gives $M_x(k)>0.412pq$ by $A|a|+B|b|\ge pq$. The same argument uses $L_x(U)>0$ to bound $u+r/2$ and $M_y(k)$. Thus $D>0.412q+Ah/p$ and $D+h>0.412p$. The upper bound on $D$ gives $h<0.226P^2$, then $0.225(p+q)>0.412P$ and $\min(p,q)>0.82P$.

Finally the contribution of $b$ to $M_x(k)+M_y(k)$ is $B|b|/2-b(v-k+t/2)$. This is nonnegative for $b\ge0$ by the wall bound, and at least $0.912B|b|$ for $b<0$. The same holds for $a$. Since $Aa+Bb=-pq$, summing the two strict side violations gives

```math
0.912pq\le M_x(k)+M_y(k)<(p+q)D-(A-q)h<0.225(p+q)^2.
```

This is impossible because $x/(1+x)^2$ is increasing on $[0,1]$ and $0.912\cdot0.82>0.225(1+0.82)^2$. This finishes the near-horizontal case and covers the remaining orientations.
