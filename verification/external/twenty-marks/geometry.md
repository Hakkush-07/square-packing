# Reducing the centres in the twenty-mark cover

[Lean](../../../SquarePacking/Piercing/SideThree/Twenty/Boxes.lean) derives the centre reduction from the box and width checks. Its [disk estimates](../../../SquarePacking/CubePacking/Geometry/DiskBounds.lean) and [chord argument](../../../SquarePacking/Piercing/SideThree/Twenty/Chords.lean) apply to real orthogonal frames. The [arithmetic script](reduction.py) checks the bounds used by the centre and width subdivisions, including the limiting cases of the angular parametrization.

Let $T=R[-.5,.5]^3$ be a unit cube translated to the origin. Write $X,Y,Z$ for the rows of its orthogonal matrix, $w_i$ for the sum of the absolute entries of row $i$ and $d_i=1-w_i/2$. Thus $.13<d_i\le.5$. This page gives the geometric inputs used to accept centre boxes before the five final orientation checks. [Proof and role of the boxes](proof.md#covering-freely-rotated-cubes)

## Boxes and disks inside a tile

The inner box $|u_i|\le d_i$ is contained in $T$. The same conclusion holds if one coordinate is bounded by $.305$ and the other two by their respective $d_i$. For a column $a$, reflect rows to make its entries nonnegative. If the distinguished coordinate is the second, the test for this column reduces to

```math
a_1(2-w_1)+a_2 h+a_3(2-w_3)\le1,\qquad h=2-w_2\;\text{or}\;h=.61.
```

For fixed $a$ rotate the remaining columns in $a^\perp$. The part subtracted on the left is a nonnegative sum of absolute sinusoids and is concave between successive zero entries. Its minimum occurs with a zero in one of those columns. When the zero is in the third row, the absolute columns have the form $(pq,pr,t),(r,q,0),(tq,tr,p)$ with $p^2+t^2=q^2+r^2=1$ and all entries nonnegative. For the inner box, permute rows to use this form. Substitution gives $p(q+r-qr-t)\le1-t$ from $q+r-qr\le1$.

For $h=.61$ a zero in the second row gives an upper bound $1-(1-p)^2+t(.61-p)\le1$. Otherwise interchange the first and third rows if necessary. One minus the left-hand side then equals $(1-t)^2-p[2q-(p+t)q^2-qr-t+.61r]$. Substituting first-quadrant half-angle parameters for $(p,t)$ and $(q,r)$ leaves a positive denominator and the factor $1-u$ times the bivariate polynomial in the centre checker. It tests all 720 Bernstein coefficients on a $6\times6$ subdivision. This is the zero-entry argument of the 22-cube proof applied to Hosono’s inner box and the larger offsets needed here. [Polynomial and coefficients](centers.py) · [22-cube manuscript](../../../papers/twenty-two-unit-cubes-require-a-cube-of-side-three.pdf)

For $(e,\rho)=(0,.393),(.1,.437),(.086,.431)$ the tile contains every point with $|u_1|\le\max(e,d_1-e)$ and $u_2^2+u_3^2\le\rho^2$. The inscribed ball covers $|u_1|\le e$. For the other points write $a$ for the magnitude of the first entry of a column and $b=\sqrt{1-a^2}$. The row bound $w_1\ge a+b$ and Cauchy–Schwarz reduce the test to $1-a(2-2e-a-b)-2\rho b\ge0$. Setting $(a,b)=(2v,1-v^2)/(1+v^2)$ yields a quartic in each case. Each quartic has 80 nonnegative Bernstein coefficients over 16 subintervals. [Exact disk checks](centers.py)

## When a line contains a whole unit chord

Sign the columns so that $Z_i\ge0$. Suppose $(u,v,0)\in T$. Its vertical line cuts a chord of length at least $L\in[0,1]$ if for every permutation $i,j,k$,

```math
|Y_i u-X_i v|\le (Z_j+Z_k)/2-LZ_jZ_k.
```

Each nonzero $Z_j$ gives an interval of allowed heights with radius $1/(2Z_j)$. The cofactor identity gives the distance between interval centres as $|Y_i u-X_i v|/(Z_jZ_k)$. The displayed tests give the required common length, including when an entry vanishes. For $L=1$ a chord containing centre height, with that height in $[-.5,.5]$, hits at least one of the marks at heights $\pm.5$.

Write $M_i=(Z_j+Z_k)/2-Z_jZ_k$ and $s=\sqrt{Z_j^2+Z_k^2}$. For $s>0$, setting $h=(Z_j+Z_k)/s$ gives $M_i/s=[h-s(h^2-1)]/2\ge\min(1,\sqrt2-s)/2$ by concavity on $[1,\sqrt2]$. In particular a transverse offset of length at most $.2071$ suffices. A second sufficient condition is $|u|\le d_1-.086,\quad |v|\le d_2-.086$. It follows from the sharper inequality

```math
|Y_i|d_1+|X_i|d_2\le (Z_j+Z_k)/2-\lambda Z_jZ_k,\qquad \lambda=2(\sqrt2-1).
```

To see this, write $Z=(c,sU,sV)$, $E=(s,-cU,-cV)$ and $F=(0,-V,U)$ in column order $i,j,k$. After reflections, $X=AE+eBF,\quad Y=BE-eAF$ for nonnegative unit pairs $(c,s),(U,V),(A,B)$ and $e=\pm1$. At $s=0$ the test is immediate. Interchange $j,k$ to take $e=1$. Expanding the two row widths reduces the inequality to

```math
D=U+V-A-B+s(AB-\lambda UV)
  +B(AcV-BU)_+ + A(BcU-AV)_+\ge0 .
```

If $AB\le UV$, discard the positive parts and check the endpoints $s=0,1$. Use $U+V\ge A+B$, $U+V-1=2UV/(U+V+1)\ge\lambda UV$ and $A+B\le1+AB$. Otherwise exchange $A,B$ and $U,V$ together to arrange $BU\ge AV$. Then $A\le U$ and the only positive part needed is $`A(BcU-AV)_+`$. With $m=UV/(AB)$ and $s_\ast=\sqrt{1-(AV/(BU))^2}$, the expression increases beyond $s_\ast$ and is concave before it. At $s_\ast$ use $AV/(BU)\le m$ and

```math
\frac{A+B-U-V}{AB}=\frac{2(1-m)}{A+B+U+V}
\le1-m\le\sqrt{1-m^2}(1-\lambda m).
```

The last inequality follows from $1+m+\sqrt{1-m^2}\le1+\sqrt2$. At zero one needs $(1+AB)U+B^2V\ge A+B$. Write $(A,B)=(\cos\alpha,\sin\alpha)$ and $(U,V)=(\cos\beta,\sin\beta)$ and use concavity on $0\le\beta\le\alpha$ with endpoint values $1+AB$ and $A+B$. Finally, shrinking the two offsets by $.086$ saves $.086s(A+B)\ge(1-\lambda)s^2UV$. The inner box contains the starting point at centre height.

## A strip of centres covered by two pairs

Fix $|t|\le D=\max(.2,d_1-.1)$. The inequalities $|Y_i t-X_i v|\le M_i$ give intervals of transverse offsets $v$. To obtain a common interval containing zero of length at least $\sqrt2-1$, it suffices to have

```math
M_i\ge D|Y_i|,\qquad
M_i|X_j|+M_j|X_i|\ge D Z_k+.415|X_iX_j|.
```

The first includes zero. Each individual interval is long enough by the estimate for $M_i/s$. The second bounds the gap from either interval’s upper endpoint to the other’s lower endpoint using the cofactor identity. In the parametrization above put

```math
a=|cAU+eBV|,\quad b=|cAV-eBU|,\quad
m=(U+V)/2-sUV,\quad n=(c+sV)/2-csV.
```

Here $D=\max(.2,.9-(sA+a+b)/2)\le.4$ and $m\ge.2071$. For $s>0$ the tests are $m\ge DB$ and $(m-.415A)a+nA\ge DV$. The width checker subdivides the three half-angle parameters over $[0,1]^3$ using outward-rounded integer intervals and both signs $e$. It uses an analytic estimate for the second test when $V\le.01$. Then $m\ge.49$, $n\ge.49c+.5sV$, and $a+cA\ge BV$. If $A\le.15$, the left side is at least $.427 BV\ge.4V$. If $cA\ge.82V$, its $nA$ term suffices. In the remaining case $c<.055$, $s>.998$, and the lower bound is $[(.49-.415A)B+.499A]V\ge.4V$, using $A+B\ge1+.828AB$ and $AB\le.5$. [Width checker](width.cpp)

For a centre with $-.586\le x\le-.172$, $0\le y\le.5$ and $z\ge.41$, consider the lines parallel to $y$ at $z=.61$, through $x=-.586$ and $x=-.172$. The inscribed ball for $z\le.51$, and the disk estimate for larger $z$, put both lines inside the cube at centre height. Their common $z$ offset satisfies the bound for $D$. Their $x$ offsets bracket zero and differ by $.414<\sqrt2-1$, so the interval just proved contains at least one offset. Its unit chord hits a mark at $y=\pm.5$. This explains the strip accepted directly by the centre checker. The remaining centres either pass an individual geometric test or enter one of the five orientation searches. [Centre subdivision](centers.py) · [Final orientation argument](proof.md#covering-freely-rotated-cubes)
