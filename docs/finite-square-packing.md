# Finite square packings

[All results](../README.md#results) · [Notation](notation.md) · [By tile count](#results-by-count) · [Three-term bound](#a-three-term-lower-bound) · [Constructions](#selected-constructions) · [Interpolation](#tapered-interpolation) · [Five units](#five-units-above-the-area-bound) · [Growing correction](#a-growing-area-correction) · [Proofs](#how-the-lower-bounds-work) · [Verification](#verification) · [By grid size](grid-deficiency.md#values-and-bounds-by-grid-size)

**What is the smallest square that holds $n$ unit squares?** Write $s(n)$ for its side length. The tiles may turn independently and touch along their boundaries. Their interiors must be disjoint.

For example, **$s(280)=17$**. The [side-17 certificate](#nine-deletions-from-a-square-grid) rules out every smaller square. Any packing of 285 tiles contains 280 of them, so it too needs side at least 17. Choosing cells of the $17\times17$ grid gives the matching upper bound for every count from 280 through 289. [Lean deduction](../SquarePacking/Finite/NineDeletions.lean#L72) · [Coverage and rounding](../verification/external/nine-deletions/PROOF.md)

## Results by count

The table combines the individual lower bounds proved here with selected results from other authors. Each range includes both endpoints. Its first count is sufficient to force that side and may be larger than the minimum needed. For a broader list of records, see the [Squares Project](https://squaremath.org/frontier.html).

**†** marks a reported bound. In a range, only the first count needs the [reported equality](grid-deficiency.md#reported-equalities). The linked table gives the independent result one tile later. At 42, 57 and 74, a separate local proof gives the strict bound in the last column.

| Number of squares $n$ | Exact value or bounds | Argument |
| ---: | --- | --- |
| 1 | $s(1)=1$ | [Area and the grid](../SquarePacking/Deficiency/Basic.lean#L140) |
| 2–4 | $s(n)=2$ | [Two squares](https://squaremath.org/cases/2.html) · [Three by the center argument](../SquarePacking/StripMeasure/SmallBox.lean#L89) |
| 6–9 | $s(n)=3$ | [Kearney and Shiu](https://doi.org/10.37236/1631) |
| 12–16 | $s(n)=4$ | [Lee](https://github.com/jlevy/squares/issues/1142)† |
| 20–25 | $s(n)=5$ | [Twenty squares](https://squaremath.org/cases/20.html) |
| 30–36 | $s(n)=6$ | [De Winter](https://github.com/jlevy/squares/issues/1368)† |
| 37 | $6.5<s(37)<7$ | [Half-integer board](#fifteen-strict-side-bounds) |
| 42 | $6.95\le s(42)\le7$ | [Bailey](https://github.com/jlevy/squares/issues/1466)† · [Local $s(42)>6.875$](#seven-deletions-from-a-square-grid) |
| 43–49 | $s(n)=7$ | [Vachharajani](https://github.com/jlevy/squares/issues/1444)† · [Local $s(43)\ge6.944$](#lower-bounds-for-43-and-58-squares) |
| 50 | $7.4375<s(50)<8$ | [Finite measure](#fifteen-strict-side-bounds) |
| 51 | $7.5<s(51)<8$ | [Half-integer board](#fifteen-strict-side-bounds) |
| 57 | $7.9375\le s(57)\le8$ | [De Winter](https://github.com/jlevy/squares/issues/1562)† · [Local $s(57)>7.914$](#seven-deletions-from-a-square-grid) |
| 58–64 | $s(n)=8$ | [De Winter](https://github.com/jlevy/squares/issues/1485)† · [Local $s(58)\ge7.9804$](#lower-bounds-for-43-and-58-squares) |
| 65 | $8.366602<s(65)\le5+5/\sqrt2$ | [Finite measure](#fifteen-strict-side-bounds) · [Göbel staircase](square-packing.md#local-optimality-of-staircase-packings) |
| 66 | $8.445<s(66)<9$ | [Finite measure](#fifteen-strict-side-bounds) |
| 67 | $8.5<s(67)<9$ | [Half-integer board](#fifteen-strict-side-bounds) |
| 74 | $8.95703125\le s(74)\le9$ | [De Winter](https://github.com/jlevy/squares/issues/1562)† · [Local $s(74)>8.9465$](#seven-deletions-from-a-square-grid) |
| 75–81 | $s(n)=9$ | [Lines and directional selectors](#six-deletions-from-a-square-grid) |
| 83 | $9.383<s(83)<10$ | [Finite measure](#fifteen-strict-side-bounds) |
| 84 | $9.45<s(84)<10$ | [Finite measure](#fifteen-strict-side-bounds) |
| 85 | $9.5<s(85)<10$ | [Half-integer board](#fifteen-strict-side-bounds) |
| 93–100 | $s(n)=10$ | [De Winter](https://github.com/jlevy/squares/issues/1486)† · [Local $s(93)>9.975$](#seven-deletions-from-a-square-grid) |
| 104 | $10.45<s(104)<11$ | [Finite measure](#fifteen-strict-side-bounds) |
| 105 | $10.5<s(105)<11$ | [Half-integer board](#fifteen-strict-side-bounds) |
| 114–121 | $s(n)=11$ | [Compensation between neighbors](#seven-deletions-from-a-square-grid) |
| 127 | $11.5<s(127)<12$ | [Half-integer board](#fifteen-strict-side-bounds) |
| 137–144 | $s(n)=12$ | [Seven deletions](#seven-deletions-from-a-square-grid) |
| 161–169 | $s(n)=13$ | [De Winter](https://github.com/jlevy/squares/issues/1561)† |
| 188–196 | $s(n)=14$ | [De Winter](https://github.com/jlevy/squares/issues/1549)† |
| 217–225 | $s(n)=15$ | [De Winter](https://github.com/jlevy/squares/issues/1486)† |
| 248–256 | $s(n)=16$ | [Vachharajani](https://github.com/jlevy/squares/issues/1444)† |
| 280–289 | $s(n)=17$ | [Directional selectors and points](#nine-deletions-from-a-square-grid) |
| 315–324 | $s(n)=18$ | [Directional selectors and points](#nine-deletions-from-a-square-grid) |
| 352–361 | $s(n)=19$ | [Directional selectors and points](#nine-deletions-from-a-square-grid) |
| 391–400 | $s(n)=20$ | [Directional selectors and points](#nine-deletions-from-a-square-grid) |
| 432–441 | $s(n)=21$ | [Directional selectors and points](#nine-deletions-from-a-square-grid) |
| 475–484 | $s(n)=22$ | [Inherited corner](#nine-deletions-from-a-square-grid) |
| 520–529 | $s(n)=23$ | [Inherited corner](#nine-deletions-from-a-square-grid) |
| 567–576 | $s(n)=24$ | [Transfer from side 25](#nine-deletions-from-a-square-grid) |
| 616–625 | $s(n)=25$ | [Directional selectors and points](#nine-deletions-from-a-square-grid) |
| 667–676 | $s(n)=26$ | [Transfer from side 25](#nine-deletions-from-a-square-grid) |

**Upper bounds.** The grid gives $s(n)\le k$ for $n\le k^2$. The [packings below integer sides](grid-deficiency.md#values-and-bounds-by-grid-size) fit 41, 55, 72, 90, 110 and 132 tiles below sides 7 through 12, respectively. Removing tiles preserves each strict inequality. For 65 tiles the staircase gives a more precise upper bound.

**Larger counts.** The [cited ranges](projects.md#nine-and-ten-deletions) continue the nine-deletion interval from side 27 and give $s(n)=k$ throughout $k^2-10\le n\le k^2$ from side 40. See [grid deficiency](grid-deficiency.md#guarantees-for-larger-grids) for all thresholds and the [explicit bound](grid-deficiency.md#an-explicit-deletion-bound-for-every-grid) for growing numbers of deletions.

## A three-term lower bound

**What can we say about a count missing from the table?** For every $n\ge36$, put $k=\lfloor\sqrt n\rfloor$ and $m=n-k^2$. Then

```math
\boxed{s(n)\ge B(n)=\min\left\lbrace k+1,\sqrt{n+5},4+\sqrt{(k-4)^2+m}\right\rbrace .}
```

The shifted square root controls the first part of each row. The five-unit correction takes over when the two radicals meet at side $k+5/8$. The last five counts before the next square reach the grid cap $k+1$.

**Comparison with [Hosono’s T-180](https://squaremath.org/result/t-180.html).** For every nonsquare $n\ge49$, the formula strictly improves T-180 except at the last **three** counts before each square, where both bounds are exact. This compares two general formulas. Individual bounds and [interpolation](#tapered-interpolation) can be stronger.

| $n$ | T-180 | $B(n)$ | Combined calculator |
| ---: | ---: | ---: | ---: |
| 59 | 7.8660378314 | 8 | 8 |
| 442 | 21.0282788725 | 21.0293863659 | 21.1261783166 |
| 1,040 | 32.2767484395 | 32.2842712474 | 32.3482375386 |
| 28,901 | 170.0030022330 | 170.0030120208 | 170.0030120208 |

Decimals are rounded down. Use `--simple` for the formula alone and `--details` to see which estimate wins.

```sh
python3 -IB verification/external/interpolation/lower.py --simple 59 442 1040 28901
python3 -IB verification/external/interpolation/lower.py --details 59 442 1040 28901
```

**Why the shift by four?** The same result in terms of [wasted space](wasted-space.md) is

```math
W(k+r)\ge\min\lbrace5,8r\rbrace\qquad(k\ge6,\quad 0\le r<1).
```

With at most $k^2$ tiles the waste is at least $2kr+r^2\ge8r$. With $m>0$ extra tiles, subtracting $8r$ from the waste gives $(k+r-4)^2-(k-4)^2-m$. Solving for the side gives the shifted square root. Outside the [five-unit ranges](#five-units-above-the-area-bound), a short perimeter estimate leaves 423 pairs to check. One periodic cover of side $21.1936$ and its extensions handle them all.

[A simple lower bound for square packing](../papers/a-simple-lower-bound-for-square-packing.pdf) · [LaTeX](../papers/a-simple-lower-bound-for-square-packing.tex) · [Exact checks](../verification/external/interpolation/README.md#three-term-bound) · [Partial Lean](../SquarePacking/Finite/Simple.lean#L100) · [Geometric inputs and cited bounds](verification.md#three-term-bound)

## Selected constructions

Each layout gives an upper bound on $s(n)$. Whether a smaller square works is a separate question.

| Number of squares $n$ | Upper bound | Construction |
| ---: | --- | --- |
| 1,102 | $s(1102)\le33.69959631$ | [An upright core and two tilted bands](goebel-packings.md#1102-squares-in-place-of-a-strip) |
| 1,309 | $s(1309)\le36.651401$ | [Two rectangular packings and two grids](goebel-packings.md#1309-squares-in-four-rectangles) |
| 1,544 | $s(1544)\le39.76389521$ | [Two bands with the same tilt](goebel-packings.md#1544-squares-with-one-tilt) |
| 2,127 | $s(2127)\le33+43/\sqrt{10}$ | [Two strips meeting at a corner](adding-squares.md#tilted-rows-below-three-fifths) |

The first three improve specific Göbel packings. The [full comparison table](goebel-packings.md#individual-upper-bounds) gives 24 bounds and their orientation counts. The last example fits eleven extra tiles above a $46\times46$ grid.

## How the lower bounds work

Assign weights to regions, lines or points on a board of side $L$. If every tile collects at least one unit and the tiles together can collect at most the total weight, a total below $n$ rules out $n$ tiles. The delicate step is preventing two tiles from collecting the same weight along a shared edge.

**To prove $s(n)\ge L$**, start with a hypothetical packing in a strictly smaller square. Enlarge it slightly inside the board, then shrink each enlarged tile back to unit size about its own center. Now even the closed tiles are disjoint. There is room to turn the upright tiles slightly if the certificate requires a positive tilt.

**To prove $s(n)>L$**, we must also exclude a packing at side $L$ itself. Area densities give shared edges zero weight. For line weights we need an additional argument at contact.

### Tapered interpolation

**How can one covering measure give bounds for many counts?** A periodic wall can be extended by whole units. To obtain intermediate bounds, shorten the middle of the board gradually. Near each wall the distance to that wall stays fixed. A small turn lets us fit a unit square inside the inverse image of each enlarged tile.

Let $L$ be the original side and $U$ the total mass. Write $\mathcal C(t)$ for the cost of a contraction, including the allowance for turning the tiles, and $\mathcal S(t)$ for its side after rescaling. Choose an admissible trial $0<t_0\le0.04$ and set $V=\mathcal C(t_0)$, $Y=\mathcal S(t_0)$. With the [affine rule's ramp](../SquarePacking/Finite/Interpolation/Steps.lean#L49), the same pair of costs works for **every integer** $V<n<U$.

```math
\boxed{s(n)>L-\frac{U-n}{U-V}(L-Y)}
```

A sharper rule uses the fact that $(\mathcal C(t)-U)/t$ increases strictly. Each update below keeps the cost strictly below $n$ while increasing the side. Any finite number of steps gives a valid bound.

```math
t_{i+1}=t_i\frac{U-n}{U-\mathcal C(t_i)},
\qquad \mathcal S(t_i)<\mathcal S(t_{i+1})<s(n).
```

For example, adding fifteen periods to the board of side $17.3568$ gives a cover of cost $1040.325784\ldots$. The affine rule gives $s(1040)\ge32.3482198529$. Four updates with the calculator's fixed ramp choices give **$s(1040)\ge32.3482375386$**.

```sh
python3 -IB verification/external/interpolation/bound.py --details 1040
```

The [interpolation calculator](../verification/external/interpolation/README.md#interpolation-alone) takes the best bound from 62 profiles and the area bound. [Paper](../papers/tapered-interpolation.pdf) · [LaTeX](../papers/tapered-interpolation.tex) · [Partial Lean](../SquarePacking/Finite/Interpolation.lean#L48) · [Cover checks and geometric inputs](verification.md#tapered-interpolation)

### Five units above the area bound

**If the packing beats the next grid, how much area must it leave empty?** Write $n=k^2+m$ with $1\le m\le2k$. For **$6\le k\le20$ or $k\ge610$**, a packing at side $L<k+1$ leaves **strictly more than five** units of area empty. In particular, $s(k^2+1)>\sqrt{k^2+6}$. The [grid comparison](wasted-space.md#when-can-a-packing-beat-the-grid) explains why the grid stays optimal for one unit of area beyond the point where it wastes five.

For many counts in the intervening rows we also obtain the following bound. The cap matters, for example, at $n=483$, where the optimal side is $22$ and only one unit of area is empty.

```math
s(n)^2\ge\min\lbrace (k+1)^2,n+5\rbrace .
```

For **$k\ge21$**, it suffices that **$m\ge124$ or $266m>123k$**. For $21\le k\le146$, even $m\ge k/3$ suffices. Each column below gives another sufficient condition.

| $k$ at least | 300 | 350 | 400 | 420 | 450 | 500 | 610 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $m$ at least | 52 | 10 | 5 | 4 | 3 | 2 | 1 |

**Why the bound holds.** Surround the centers of all tiles above a chosen tilt by disks. As the tilt threshold rises, the integral of the perimeter of their union is bounded by the area of the gaps. A periodic field tests the packing outside the disks. Keeping track of gaps inside the disks lets the same estimate work across a range of offsets. Near the lower grid a signed test detects even one extra tile. The proof for $k\ge610$ needs only three fixed signed tests and no enumeration of counts.

**One interpolation trial gives a whole interval.** With the notation above, suppose $V<U$, $V+5\le Y^2$ and $U-V\le2Y(L-Y)$. At $V$ the square of the affine bound starts at least five above the count and has slope at least one. Its tangent stays above $n+5$ for $V<n<U$. The original board handles $n\ge U$, including equality by a limit. Together this gives $s(n)^2\ge n+5$ for every integer $V<n\le L^2-5$.

For $21\le k\le624$ the [finite check](../verification/external/interpolation/README.md#five-unit-bound) covers **372,471 of 389,580 counts**. Interpolation, [eight deletions](#eight-deletions-from-a-square-grid) and [de Winter’s deletion bound](https://squaremath.org/result/t-458.html) account for 271,326. The perimeter tests add 101,145. The first count outside these tests is $442$. For $k=21$ they cover $443$ through $483$.

[Theorem 1 in A growing area correction for square packing](../papers/a-growing-area-correction-for-square-packing.pdf) · [Proof and grid comparison](../papers/a-growing-area-correction-for-square-packing.pdf#page=9) · [LaTeX](../papers/a-growing-area-correction-for-square-packing.tex) · [Interpolation example](../papers/tapered-interpolation.pdf#page=7) · [Partial Lean](../SquarePacking/Finite/FiveUnits.lean#L90) · [Layer estimates, cited bounds and checks](verification.md#five-units-above-the-area-bound)

### A growing area correction

**How much waste does even one extra tile force?** Write $n=k^2+m$ with $1\le m\le 2k$. For every $k\ge610$,

```math
s(n)^2\ge\min\left\lbrace (k+1)^2,n+\max\left\lbrace 5,(k/14)^{3/8}\right\rbrace\right\rbrace .
```

The second entry is a strict lower bound whenever $s(n)<k+1$. The power first exceeds five at **$k=1024$**. At $k=3584$ it equals eight, so even $3584^2+1$ tiles need side strictly greater than $\sqrt{3584^2+9}$. From $k=3097313$ the denominator improves from 14 to 11.

At larger scales, [four more choices of the Fourier parameters](../papers/a-growing-area-correction-for-square-packing.pdf#page=18) improve the denominator further. The last column also gives a [deletion bound](grid-deficiency.md#an-explicit-deletion-bound-for-every-grid).

| $k$ at least | $11\cdot10^8$ | $13\cdot20^8/2$ | $9\cdot100^8/2$ | $3\cdot10^{24}$ |
| --- | ---: | ---: | ---: | ---: |
| Denominator | $13/2$ | $9/2$ | $3$ | $2$ |

**Why the exponent appears.** Suppose a packing at side $k+r<k+1$ leaves area $E$ empty. Near the upper grid, discard lines meeting highly tilted tiles and gradually increase the weight of nearby lines. Counting chords in both directions bounds the perimeter that the remaining tiles require. For $E\ge101$ a Fourier estimate controls the tilt energy on a noninteger board. Together the estimates give $k<14E^{8/3}$, improving to $k<11E^{8/3}$ in the large-waste range.

**Which bound wins?** The table gives lower bounds on $s(n)^2-n$ rounded down. Interpolation depends on the offset within a row. The growing correction uses the same formula for every offset, up to the grid cap.

| $n$ | $k$ | Interpolation with area | Growing correction |
| ---: | ---: | ---: | ---: |
| 390937 | 625 | 4.2521 | **5** |
| 391250 | 625 | **5.4181** | 5 |
| 1049600 | 1024 | 4.4790 | **5.0010** |
| 12848640 | 3584 | 0 | **8** |

For each extended profile, $L^2-U$ bounds the area correction from every trial, every iterate and the affine rule. This ceiling eventually decreases linearly. For the [62 profiles](../verification/external/interpolation/profiles.csv) extended to row $k$, all ceilings are **below five from $1024$** and **below zero from $3355$**. Other profiles could behave differently.

The [combined calculator](../verification/external/interpolation/README.md#calculate-a-lower-bound) compares area, the [three-term formula](#a-three-term-lower-bound), both interpolation rules, the area corrections, [finite side bounds](#results-by-count) and [deletion bounds](grid-deficiency.md#an-explicit-deletion-bound-for-every-grid). Use `--details` to see which estimate wins. The output flags [reported equalities](grid-deficiency.md#reported-equalities), [external ranges](projects.md#nine-and-ten-deletions) for nine and ten deletions and [reported lower bounds](#seven-deletions-from-a-square-grid) when used. Use `--no-reports` to exclude them.

```sh
python3 -IB verification/external/interpolation/lower.py --details 390937 391250 1049600 12848640
python3 -IB verification/external/interpolation/lower.py --no-reports --details 37 42 43 58 93
```

[Theorem 2 in A growing area correction for square packing](../papers/a-growing-area-correction-for-square-packing.pdf) · [Comparison with interpolation](../papers/a-growing-area-correction-for-square-packing.pdf#page=19) · [LaTeX](../papers/a-growing-area-correction-for-square-packing.tex) · [Partial Lean](../SquarePacking/Finite/Growth.lean#L78) · [Chord and Fourier estimates and checks](verification.md#a-growing-area-correction)

### Fifteen strict side bounds

The [original fifteen measures](../verification/external/square-packing/data/finite/) use area densities. They adapt measures by Hiroaki Hosono and Joost de Winter. The [source notes](../verification/external/square-packing/PROVENANCE.md#finite-measures) describe the changes for each tile count.

- The six half-integer boards exclude 37, 51, 67, 85, 105 and 127 tiles. They establish the [sharp waste bound](wasted-space.md#how-little-can-half-a-unit-cost) for sides 6.5 through 11.5 in steps of one. At side 6.5, for example, the total mass is $36.99998999997$, just below 37.
- At 50, 66, 84 and 104 tiles the bounds give [a common estimate](../SquarePacking/Finite/Endpoints.lean#L98) of $s(k^2+k-6)>k+7/16$ for $7\le k\le10$.
- The cases 65 and 83 enter the [comparison with the grid](wasted-space.md#when-can-a-packing-beat-the-grid). At 65 the margin in the waste inequality is only $8.366602^2-65-5=0.000029026404$.
- For 42, 74 and 93 tiles the original strict lower bounds were $6.8729$, $8.8882$ and $9.9$. The [seven-deletion proofs](#seven-deletions-from-a-square-grid) improve all three independently of the reports. The earlier proof already excludes 93 tiles at side $9.9$, so the [waste there](../SquarePacking/Finite/Endpoints.lean#L113) is at least $9.9^2-92=6.01$.

**Verification.** Lean [deduces strict inequalities](../SquarePacking/Finite/Endpoints.lean#L63) from the measures. The triangle test uses the [planar Brunn–Minkowski inequality](../SquarePacking/Finite/Patches/Triangle.lean#L27). The [finite checks](verification.md#finite-squares-and-half-integer-rectangles) bound the mass and check coverage over all tile placements. The separate grid comparison also uses [32 cited bounds](../verification/external/square-packing/data/survey.csv).

[Finite measures in the paper](../papers/how-little-can-half-a-unit-cost.pdf#page=3) · [All 47 inputs](../verification/external/square-packing/inputs.txt) · [Minimum sides from the strip measure](square-packing.md#minimum-side-lengths-from-the-strip-measure)

### Six deletions from a square grid

```math
s(k^2-6)=k\qquad(k\ge9).
```

Even after rearranging and rotating all the remaining tiles, we still need the original side length. In terms of [grid deficiency](grid-deficiency.md), this says $c^\ast(k)\ge6$ and $D(k)\ge7$ for $k\ge9$.

With the [reported results for 30, 43 and 58](grid-deficiency.md#reported-equalities), the same equality holds from side six. Since [19 fit below side five](https://squaremath.org/cases/19.html), these inputs give [exactly $K(6)=6$](../SquarePacking/Deficiency/Thresholds/Deletions.lean#L24).

**The rectangle bound.** For integers $a,b\ge14$ a covering measure on $[0,a]\times[0,b]$ has mass $ab-6.258339660$ and gives every contained closed unit square mass at least one. If both dimensions shrink strictly, the tile centers can be dilated by a common factor above one. The resulting closed tiles are disjoint, so even line masses count at most once. The rectangle therefore holds at most $ab-7$ squares.

[Vachharajani](https://github.com/jlevy/squares/issues/1261) proved $s(190)=14$ and proposed extending the periodic walls. [De Winter](https://github.com/jlevy/squares/issues/1290) established the square cases from 10 to 31. The new argument removes exactly $0.000000582$ from each period of the wall, bringing its cost down to $5.8$, the least possible with the area patch starting at that depth. The saving then stays constant for rectangles of any aspect ratio. The [certificates for sides 10–13](../verification/external/six-deletions/README.md#earlier-finite-inputs) are de Winter’s, including $s(94)=10$.

**Side nine.** The first local case is $s(75)=9$. Keeping the original corner weights through depth four would force any covering measure to cost at least $75.070849948$. The [side-nine certificate](../verification/external/six-deletions/README.md#side-nine) instead reoptimizes the entire board and combines line masses with directional selectors. Each selector pays a family of pairwise intersecting squares. Once the closed tiles are disjoint it can pay at most once. The two geometric checks use different thresholds. Even at the lower one, 75 tiles require $`74\,812\,500\,000`$ units of charge, more than the available $`74\,804\,053\,508`$.

The [corner obstruction](../verification/external/six-deletions/README.md#limits-of-the-corner-construction) also limits which weights we can reuse at sides 6–8.

**Consequence for cubes.** The [six-face transfer](cubic-asymptotics.md#seven-deletions-from-a-cubic-grid) turns the square theorem into $s_3(k^3-7)=k$ for $k\ge9$.

**Lean + computation.** Lean proves the [rectangle bound](../SquarePacking/Finite/SixDeletions.lean#L21), [side nine](../SquarePacking/Finite/SixDeletions.lean#L41) and the [uniform square theorem](../SquarePacking/Finite/SixDeletions.lean#L55). The [external checks](../verification/external/six-deletions/README.md) verify the wall and corner estimates, check the side-nine data in two ways and replay the four earlier certificates.

[Paper](../papers/six-deletions-from-a-square-grid.pdf) · [LaTeX source](../papers/six-deletions-from-a-square-grid.tex) · [Lean theorems](../SquarePacking/Finite/SixDeletions.lean) · [Verification](verification.md#six-deletions)

#### Lower bounds for 43 and 58 squares

Independently of the reports of [$s(43)=7$](https://github.com/jlevy/squares/issues/1444) and [$s(58)=8$](https://github.com/jlevy/squares/issues/1485), two shorter boards give

```math
\frac{868}{125}=6.944\le s(43)\le7,
\qquad
\frac{19951}{2500}=7.9804\le s(58)\le8.
```

Both lower bounds allow arbitrary rotations. The upper bounds come from deleting six cells of the grid. The certificates exclude every side **strictly below** the left endpoints. They allow equality at those endpoints.

The construction starts with [Joost de Winter’s line weights, selectors and checkers](https://github.com/jlevy/squares/issues/1330). The new boards retain the line arrays and move the mesh to the new side length. For 43 squares, six selector weights increase and 16 point patterns are added. For 58, four weights increase and 31 patterns are added.

One repair illustrates why the symmetry matters. On the board of side $6.944$, the point $(3.472,2.25)$ lies on the vertical midline. A tile centered near $(3.33134,2.21830)$ contains this point at every angle. The point and its reflection therefore pay twice at that location. The [exact ledger and two geometric checks](../verification/external/six-deletions/shortened/) account for all eight images of every pattern.

**Verification.** Lean bounds the total charge for [43](../SquarePacking/Finite/SixDeletions/Shortened.lean#L86) and [58](../SquarePacking/Finite/SixDeletions/Shortened.lean#L91) tiles using the [board data](../SquarePacking/Finite/SixDeletions/Shortened.lean#L42). Two [geometric checks per board](../verification/external/six-deletions/shortened/README.md#geometric-checks) verify the minimum charge on a single tilted tile.

[Lean deduction](../SquarePacking/Finite/SixDeletions/Shortened.lean#L54) · [Verification commands](verification.md#lower-bounds-for-43-and-58-squares)

### Seven deletions from a square grid

Can $k^2-7$ unit squares fit below side $k$? For $11\le k\le14$ the answer is **no**. At $7\le k\le10$ we obtain strict lower bounds. The starting fields come from [Joost de Winter’s finite calculations](../verification/external/seven-deletions/README.md#sources-and-licenses), building on Poojan Vachharajani’s line measures.

**Shared edges.** For [42](../SquarePacking/Finite/SevenDeletions.lean#L14), [57](../SquarePacking/Finite/SevenDeletions.lean#L19) and [74](../SquarePacking/Finite/SevenDeletions.lean#L24) squares, a [one-sided limit](../SquarePacking/Finite/SevenDeletions/Boundary.lean) assigns each point of a weighted line to at most one tile. This excludes the endpoints $6.875$, $7.914$ and $8.9465$ themselves.

Bailey [reports $s(42)\ge6.95$](https://github.com/jlevy/squares/issues/1466). De Winter [reports $s(57)\ge7.9375$ and $s(74)\ge8.95703125$](https://github.com/jlevy/squares/issues/1562). These improve the lower bounds without deciding whether the full grid side is necessary.

**Why the bound for 93 is strict.** At [side $399/40=9.975$](../SquarePacking/Finite/SevenDeletions.lean#L29) the field uses shifted projections. Every tilted tile receives the full charge. Moving and turning the tiles slightly can create overlaps, but the [contact argument](../SquarePacking/Finite/SevenDeletions/Contact.lean) shows that the charge counted twice tends to zero. The field falls $`472\,509`$ ticks short of paying for $93$ tiles, which excludes the endpoint itself. De Winter’s [reported $s(93)=10$](https://github.com/jlevy/squares/issues/1486) extends the seven-deletion range to [every $k\ge10$](../SquarePacking/Deficiency/Thresholds/Deletions.lean#L38).

**Why 114 is different.** In the [side-eleven proof](../SquarePacking/Finite/SevenDeletions.lean#L39) the charge on a single tile can fall short. In twelve exceptional regions a tile with a deficit misses a nearby weighted segment. If another tile reaches the segment, that neighbor has enough surplus to pay the deficit. Otherwise the unused weight pays it. A triangle-free graph bounds how often a neighbor can be asked to pay. Grouping the remaining eight regions by center separation leaves a strict margin of $`461\,172`$ ticks.

**Larger boards.** For [137](../SquarePacking/Finite/SevenDeletions.lean#L51), [162](../SquarePacking/Finite/SevenDeletions.lean#L54) and [189](../SquarePacking/Finite/SevenDeletions.lean#L57) tiles we can separate the closed tiles by enlargement and check the charge on each tile directly. The [combined seven-deletion range](grid-deficiency.md#guarantees-for-larger-grids) uses the separate results of [de Winter](https://github.com/jlevy/squares/issues/1325), [his further finite calculations](https://github.com/jlevy/squares/issues/1330) and [Vachharajani](https://github.com/jlevy/squares/issues/1331).

**Lean + computation.** Lean [constructs the fields](../SquarePacking/Finite/SevenDeletions/Lines.lean) and [assigns the payments](../SquarePacking/Finite/SevenDeletions/Requests.lean) from local interval and graph tests. The [eight replays and real-arithmetic checks](../verification/external/seven-deletions/README.md) supply those tests.

**Consequence for cubes.** The [combined planar result](../SquarePacking/Finite/SevenDeletions.lean#L77) and the [half-strip transfer](cubic-asymptotics.md#nine-through-twelve-deletions-from-a-cubic-grid) give $s_3(n)=k$ for $k^3-9\le n\le k^3$ at every $k\ge11$. [Lean proof and inputs](../SquarePacking/CubePacking/NineDeletions.lean#L26) · The report at 93 adds side 10.

[Paper](../papers/seven-deletions-from-a-square-grid.pdf) · [LaTeX source](../papers/seven-deletions-from-a-square-grid.tex) · [Lean theorems](../SquarePacking/Finite/SevenDeletions.lean) · [Verification](verification.md#seven-deletions)

### Eight deletions from a square grid

Combining the five local proofs with the [cited inputs below](#combined-range) gives the full range

```math
s(k^2-8)=k\qquad(k\ge13).
```

The five cases proved here sharpen [Joost de Winter’s earlier lower bounds](https://github.com/jlevy/squares/issues/1330) to exact values. Each certificate gives every tilted tile at least one unit of charge. The board has less total charge than the required count. At side 19 the difference is less than $0.001$.

| Exact value | Earlier lower bound | Certificate mass | Data | Interval in Lean |
| --- | ---: | ---: | --- | --- |
| $s(281)=17$ | 16.97 | $280.96314915\ldots$ | [Field](../verification/external/eight-deletions/selectors/17/cover.txt) · [Points](../verification/external/eight-deletions/selectors/17/credits.txt) | [281–289](../SquarePacking/Finite/EightDeletions/Selectors.lean#L165) |
| $s(316)=18$ | 17.974 | $315.98329300\ldots$ | [Field](../verification/external/eight-deletions/selectors/18/cover.txt) · [Points](../verification/external/eight-deletions/selectors/18/credits.txt) | [316–324](../SquarePacking/Finite/EightDeletions/Selectors.lean#L174) |
| $s(353)=19$ | 18.971 | $352.99935047\ldots$ | [Cell and line weights](../verification/external/eight-deletions/cover_k19.txt) | [353–361](../SquarePacking/Finite/EightDeletions.lean#L145) |
| $s(392)=20$ | 19.975 | $391.99943505\ldots$ | [Cell and line weights](../verification/external/eight-deletions/cover_k20.txt) | [392–400](../SquarePacking/Finite/EightDeletions.lean#L154) |
| $s(433)=21$ | 20.974 | $432.99870001\ldots$ | [Cell and line weights](../verification/external/eight-deletions/cover_k21.txt) | [433–441](../SquarePacking/Finite/EightDeletions.lean#L163) |

**Sides 17 and 18.** A directional selector specifies a value in each projection. A tile claims it when all those values lie in its projections. A line separating two tiles shows why they cannot both claim it. We extended [Poojan Vachharajani’s side-16 field](https://github.com/jlevy/squares/issues/1444) through the center by reflecting half a strip at side 17 and repeating a full strip at side 18. After refitting the weights, a few [point masses](../verification/external/eight-deletions/selectors/PROOF.md#3-reduced-domain-and-exceptional-cells) cover the remaining shortfalls. One point can work for an entire cell of possible tile centers at every angle.

**Sides 19 through 21.** Here the mass lies on small cells and segments of integer grid lines. The side-21 construction refines [de Winter’s side-22 measure](https://github.com/jlevy/squares/issues/1416) near integer lines. For side 20 we cropped the side-21 table and reoptimized the weights up to symmetry. At side 19 the crop still weighed about $353.03437$. Halving the mesh spacing from $1/24$ to $1/48$ brought the mass below 353 while covering even nearly upright tiles.

#### Combined range

The [Lean corollary](../SquarePacking/Finite/EightDeletions.lean#L190) combines the five local certificates with [seven cited inputs](projects.md#where-the-eight-deletion-result-comes-from) covering sides 13–16, 22, 23 and every side from 24. Each local proof is independent of those equalities.

**Lean + computation.** Each Lean interval theorem takes the exact mass and single-tile coverage as hypotheses. [Lean evaluates the masses](../verification/external/eight-deletions/Check.lean) from the files in the table. Separate programs check coverage over all placements. Written proofs justify the interval bounds and rounding used by the [selector checker at sides 17–18](../verification/external/eight-deletions/selectors/PROOF.md) and the [area and line checker at sides 19–21](../verification/external/eight-deletions/PROOF.md).

[Selector proof and checks for 17–18](../verification/external/eight-deletions/selectors/README.md) · [Area and line proof and checks for 19–21](../verification/external/eight-deletions/README.md) · [Verification scope](verification.md#eight-deletions)

**Consequence for cubes.** The [half-strip transfer](cubic-asymptotics.md#nine-through-twelve-deletions-from-a-cubic-grid) turns eight planar deletions into ten cubic deletions. For every integer $k\ge13$, the minimum cubic side is $s_3(n)=k$ throughout $k^3-10\le n\le k^3$. [Lean proof and inputs](../SquarePacking/CubePacking/TenDeletions.lean#L26)

### Nine deletions from a square grid

For every integer $k\ge17$ we get

```math
s(n)=k\qquad(k^2-9\le n\le k^2).
```

The [ten certificates](../verification/external/nine-deletions/README.md) cover sides 17–26. The [cited results](projects.md#nine-and-ten-deletions) take over at 27. This gives [$K(9)\le17$](../SquarePacking/Deficiency/Thresholds/Deletions.lean#L54).

**Why the count works.** A packing in a smaller square would give disjoint closed tilted tiles inside the open board after moving the centers apart and slightly rotating the upright tiles. A selector specifies a projection value in every direction. A tile claims the selector if its projections contain all these values. A separating line prevents two disjoint tiles from claiming the same selector. Point masses are the special case where all values come from one point.

If each tile claims at least $\theta$ and the total mass is $M$, there are at most $M/\theta$ tiles. At side 17 this ratio is about $279.977680$, ruling out 280 tiles. [Lean checks all ten strict inequalities](../SquarePacking/Finite/NineDeletions.lean#L43) using integer arithmetic.

**Reusing the certificates.** Six sides use full coverage checks. The other four use two observations.

- **Sides 22 and 23.** The two coordinate projections force the anchor of each claimed selector into the tile’s bounding box. Inside a corner of side $19/2$ we can therefore [reuse the previous board’s coverage](../verification/external/nine-deletions/PROOF.md#8-reusing-a-corner) by keeping the same rows and at least the old point weights. Only placements outside these corners need a new check.
- **Sides 24 and 26.** Reflect the tile into the lower left quarter by its center. It lies in a square of side $k/2+3/4$ since its radius is $1/\sqrt2$. Keep whole rows from side 25 that can pay there. Give each orbit under the new board’s symmetries the largest retained weight in that orbit. This [preserves coverage](../verification/external/nine-deletions/PROOF.md#9-two-transfers-from-side-25) in both directions of transfer. The mass test is separate for each side.

**What must an optimal packing look like?** At sides 17–26 every packing of $k^2-9$ squares in the closed board contains a chain of $k$ upright tiles joining opposite walls. Neighbors share an edge segment of positive length, though the chain can step sideways. The [written proof](../verification/external/nine-deletions/CHAINS.md) uses the clearance in the point tests and gives a count of upright tiles for larger packings.

**Consequence for cubes.** The [half-strip transfer](cubic-asymptotics.md#nine-through-twelve-deletions-from-a-cubic-grid) gives $s_3(n)=k$ throughout $k^3-11\le n\le k^3$ for $k\ge17$.

[Lean interval](../SquarePacking/Finite/NineDeletions.lean#L91) · [Geometric proof](../verification/external/nine-deletions/PROOF.md) · [Verification](verification.md#nine-deletions)

## Questions left by the bounds

- **Can 247 tiles fit below side 16?** A strict packing would show that the [nine-deletion threshold](grid-deficiency.md#fixed-deletion-thresholds) is exactly 17, given the cited range.
- **Can 74 tiles fit below side nine?** Such a packing would make the seven-deletion threshold exactly 10, given the reported equality at 93 and the larger cases.
- **How early does side 17 become necessary?** The certificate starts at 280, while [273 fit below 17](https://squaremath.org/cases/273.html). The counts 274 through 279 lie between those results.

## Verification

The [proof coverage guide](verification.md#proof-coverage) explains the labels. The intervals use [monotonicity and the square grid](../SquarePacking/Deficiency/Basic.lean#L135). Cited cases in the first table link to their sources.

| Claim | Proof and inputs |
| --- | --- |
| Three-term bound | **Partial Lean + computation** · [Bound for every count from 36](../SquarePacking/Finite/Simple.lean#L100) · [Comparison with T-180](../SquarePacking/Finite/Simple/Comparison.lean#L29) · [Inputs and checks](verification.md#three-term-bound) |
| Tapered interpolation | **Partial Lean** · [Affine and iterative bounds](../SquarePacking/Finite/Interpolation.lean#L47) from [geometric inputs](../SquarePacking/Finite/Interpolation/Comparison.lean#L104) · [Coverage, algebra and remaining argument](verification.md#tapered-interpolation) |
| Five-unit bound | **Partial Lean + computation** · [Finite and uniform deductions](../SquarePacking/Finite/FiveUnits.lean#L90) · [Geometric inputs, interval checks and cited bounds](verification.md#five-units-above-the-area-bound) |
| Growing correction | **Partial Lean + computation** · [Strict and capped bounds](../SquarePacking/Finite/Growth.lean#L78) · [Profile ceiling](../SquarePacking/Finite/Interpolation/Ceiling.lean#L18) · [Geometric arguments, Fourier estimate and exact checks](verification.md#a-growing-area-correction) |
| Fifteen strict bounds | **Lean + computation** · [Endpoint deductions](../SquarePacking/Finite/Endpoints.lean#L94) · [Checks of the finite measures](../verification/external/square-packing/README.md#local-and-cited-inputs) |
| Six deletions at sides 9–13 | **Lean + computation** · [Strict enlargement](../SquarePacking/Finite/StrictCover.lean) · [Side-nine cover](../SquarePacking/Finite/SixDeletions/Nine.lean) · [Replays of de Winter’s certificates](../verification/external/six-deletions/README.md#earlier-finite-inputs) |
| Rectangle bound from side 14 | **Lean + computation** · [Wall budget](../SquarePacking/Finite/SixDeletions/Budget.lean) · [Cap and line density](../SquarePacking/Finite/SixDeletions/CapLine.lean) · [Local interpolation](../SquarePacking/Finite/SixDeletions/Interpolation.lean) · [Extension to rectangles](../SquarePacking/Finite/SixDeletions/Extension.lean) · [Checks](verification.md#six-deletions) |
| Local lower bounds at 43 and 58 | **Lean + computation** · [Line and selector budgets](../SquarePacking/Finite/SixDeletions/Shortened.lean#L42) · [Checks](verification.md#lower-bounds-for-43-and-58-squares) |
| Seven deletions at sides 7–14 | **Lean + computation** · [Ownership and selector counting](../SquarePacking/Finite/SevenDeletions/Charge.lean) · [Rotation after enlargement](../SquarePacking/Finite/SevenDeletions/Tilt.lean) · [Eight checks](verification.md#seven-deletions) |
| Eight deletions at sides 17–18 | **Lean + computation** · [Point test](../SquarePacking/Finite/EightDeletions/Selectors.lean#L106) · [Selector counting](../SquarePacking/Finite/EightDeletions/Selectors.lean#L137) · [Coverage](../verification/external/eight-deletions/selectors/README.md#replay) · [Interval and rounding argument](../verification/external/eight-deletions/selectors/PROOF.md) |
| Eight deletions at sides 19–21 | **Lean + computation** · [Reflected charges](../SquarePacking/Finite/EightDeletions.lean#L63) · [Disjoint counting](../SquarePacking/Finite/EightDeletions.lean#L99) · [Coverage](../verification/external/eight-deletions/README.md#replay) · [Interval and rounding argument](../verification/external/eight-deletions/PROOF.md) |
| Nine deletions at sides 17–26 | **Lean + computation** · [Counting and transfers](../SquarePacking/Finite/NineDeletions.lean#L72) · [Coverage and row checks](../verification/external/nine-deletions/README.md) · [Rounding argument](../verification/external/nine-deletions/PROOF.md) |
| Opposite-wall chains at sides 17–26 | **Written proof** · [Perturbation and point clearance](../verification/external/nine-deletions/CHAINS.md) using the same certificates |
| Selected constructions | **Computation** · [Rational layouts](../verification/external/goebel/README.md) · [Exact coordinates at 2,127](../verification/external/tilted-rows/README.md#exact-coordinates) · Lean also [assembles the 1,309 tiles](../SquarePacking/Finite/Goebel/Composition.lean) from the two checked blocks. |

The [corner obstruction](../SquarePacking/Finite/SixDeletions/ProbeLimits.lean) explains why the weights had to change. The proof of $s(75)=9$ uses only the final side-nine certificate.

[Finite results in Lean](lean.md#checking-the-finite-square-results) · [Run the external checks](verification.md#external-computation) · [Finite cube packings](finite-cube-packing.md)
