# Grid deficiency

[All results](../README.md#results) · [Notation](notation.md) · [Main results](#main-results) · [By grid size](#values-and-bounds-by-grid-size) · [By deletion count](#fixed-deletion-thresholds) · [Rectangles](#rectangle-deficiency) · [Limiting coefficient](#the-limiting-grid-deficiency) · [Open questions](#open-questions) · [Verification](#verification)

**How many tiles must we remove from a square grid before the rest fit in a smaller square?** We can rearrange the remaining unit squares and rotate each one freely. They may touch, but their interiors must stay disjoint.

Start with nine tiles. [Kearney and Shiu](https://doi.org/10.37236/1631) showed that after three deletions the six remaining squares still need side three. Remove one more and [five fit at side $2+1/\sqrt2$](https://erich-friedman.github.io/papers/squares/squares.html).

<p align="center">
  <img src="assets/shrinking-square.gif" width="320" alt="Four tiles disappear from a three-by-three grid. The center square turns and the corner squares slide inward as the boundary shrinks.">
</p>

For a $k\times k$ grid, write $c^\ast(k)$ for the **most deletions that still force side $k$** and $D(k)$ for the **fewest that allow a strictly smaller side**. Thus $c^\ast(3)=3$ and $D(3)=4$. The thresholds differ by one for every positive integer $k$ and grow at the same rate.

```math
D(k)=c^\ast(k)+1\sim C_\ast k^{3/8},\qquad C_\ast=\frac{64}{18^{3/8}}=21.649744958009\ldots
```

The [lower bound](#the-limiting-grid-deficiency) is proved in Lean. The matching upper bound comes from [Hosono’s Theorem 2](https://github.com/wand125/square-packing/blob/b4ed315701592dab2b5013aa07f6d749369dcd5d/problems/square-deficiency/PAPER.md). For all sufficiently large grids, deleting $\lfloor21k^{3/8}\rfloor$ tiles still forces side $k$, while deleting $\lfloor22k^{3/8}\rfloor$ lets the rest fit in a smaller square.

## Main results

| Question | Answer | Proof and inputs |
| --- | --- | --- |
| [What happens on small grids?](#values-and-bounds-by-grid-size) | The table covers sides 1–26. For example, $c^\ast(5)=5$ and $6\le c^\ast(9)\le8$. | [Packing checks](verification.md#grid-deficiency-tables) and [reported results](#reported-equalities) |
| [When do fixed deletions stop helping?](#fixed-deletion-thresholds) | Including reported cases, $K(6)=6$ and $K(7),K(8),K(9),K(10)$ are at most $10,13,17,40$, respectively. | [Lean + computation and cited cases](#guarantees-for-larger-grids) |
| [How do the starting sides combine?](#combining-last-failures) | The least starting sides satisfy $K(d+e)\ge K(d)+K(e)-2$ for $d,e\ge1$. The loss of two is sharp. | [Lean](../SquarePacking/Deficiency/Thresholds/Propagation.lean#L58) + [corner check and inputs for sharpness](verification.md#fixed-deletion-thresholds) |
| [How fast does the starting side grow?](#growth-and-limits-of-the-starting-side) | $K(d)\sim(9/32768)d^{8/3}$. Consecutive starting sides have ratio tending to one. | [Lean](../SquarePacking/Deficiency/SharpLimit.lean#L42) with [Hosono’s upper bound](verification.md#the-limiting-grid-deficiency) |
| [How much waste is there just below an integer?](#the-jump-in-wasted-space) | It tends to $D(k)$ as the side approaches $k$ from below, then drops to zero at $k$. | [Lean](../SquarePacking/Deficiency.lean#L32) |
| [How fast does the cost grow?](#the-cost-of-shrinking-a-perfectly-tiled-square) | The order is $k^{3/8}$. Four orientations suffice. With only three the cost grows like $k^{2/5}$. | Lean for the [unrestricted order](../SquarePacking/Deficiency/Asymptotics.lean#L33) and [orientation bounds](orientations.md#verification) |
| [What if either side of a rectangle may shrink?](#rectangle-deficiency) | For shorter side $m$, the cost is asymptotic to $\frac{32}{18^{3/8}}m^{3/8}$ uniformly over all aspect ratios. At fixed height it [eventually stays constant](#what-changes-as-the-rectangle-gets-longer). | [Lean lower bound](../SquarePacking/Deficiency/Rectangle/Directional.lean#L43) · [Limit with Hosono’s band](verification.md#sharp-rectangle-deficiency) · [Paper](../papers/sharp-grid-deficiency-in-rectangles.pdf) |
| [What if only one side of a square needs to shrink?](#shrinking-one-side-of-a-square) | The deletion cost is asymptotically half the cost of shrinking both sides. | [Lean lower bound](../SquarePacking/Deficiency/Rectangle/Lower.lean#L44) · [Limits and cited inputs](verification.md#one-sided-square-deficiency) |
| [What can we guarantee on a given grid?](#an-explicit-deletion-bound-for-every-grid) | For every $k\ge2$, removing $\lfloor(2k/23)^{3/8}\rfloor$ tiles still forces side $k$. | [Partial Lean](../SquarePacking/Deficiency/Effective/Bound.lean#L104) · [Paper, checks and cited bound](verification.md#effective-deficiency) |
| [How much can the threshold increase in $r$ steps?](#twelve-steps-and-a-reusable-corner) | At most $r$ for $r\ge12$, $r-1$ for $r\ge17$, $r-2$ for $r\ge20$ and $r-3$ for $r\ge22$. | [Lean](../SquarePacking/Deficiency/Steps/Envelope.lean#L99) + [computation](verification.md#twelve-steps) |
| [What fixes the leading coefficient?](#the-limiting-grid-deficiency) | Two passages across each typical section and one bound on the area spent along all four walls give the lower bound $C_\ast$. Hosono’s construction attains this coefficient asymptotically. | [Lean limit](../SquarePacking/Deficiency/SharpLimit.lean#L36) with [cited upper bound](verification.md#the-limiting-grid-deficiency) |
| [How far apart are the starting sides?](#gaps-between-starting-sides) | The mean of $(K(d+1)-K(d))/d^{5/3}$ tends to $3/4096$. The mean alone does not determine whether the individual ratios converge. | [Lean](../SquarePacking/Deficiency/SharpLimit.lean#L59) with [Hosono’s upper bound](verification.md#the-limiting-grid-deficiency) |

## Values and bounds by grid size

Write $s(n)$ for the least square side that holds $n$ tiles. The [finite square packing catalogue](finite-square-packing.md#results-by-count) lists bounds by tile count. Here each row starts from a grid side and uses two counts. If $a$ tiles fit below side $k$ but $b$ tiles require side $k$, then

```math
k^2-b\le c^\ast(k)\le k^2-a-1.
```

Consecutive counts give an exact answer. At side five, 19 tiles fit below five and 20 require five, so $c^\ast(5)=5$. At side nine, [72 tiles fit below nine](../verification/external/grid-deficiency/data/72.txt) and [75 require nine](finite-square-packing.md#six-deletions-from-a-square-grid). Only 73 and 74 lie between them, giving $6\le c^\ast(9)\le8$.

![Grid deficiency for sides 1 through 26. The first six values are exact with the marked reports. The lower endpoint reaches nine at side 17 and stays there through side 26.](assets/grid-deficiency.svg)

Each range includes both endpoints. **†** marks a lower endpoint that uses a [reported equality](#reported-equalities). The last two columns give the witnesses for the upper and lower endpoints, respectively.

| Grid side $k$ | $c^\ast(k)$ | Tiles fitting below $k$ | Tiles requiring $k$ |
| ---: | ---: | ---: | ---: |
| 1 | **0** | 0 | 1 |
| 2 | **2** | 1 | [2](https://squaremath.org/cases/2.html) |
| 3 | **3** | [5](https://squaremath.org/cases/5.html) | [6](https://doi.org/10.37236/1631) |
| 4 | **4**† | [11](https://squaremath.org/cases/11.html) | [12](https://github.com/hol-light-family/SquarePacking/tree/3f2174f00ccaf956b36b88bb992909a8c83ab5f3/n12) |
| 5 | **5** | [19](https://squaremath.org/cases/19.html) | [20](https://squaremath.org/cases/20.html) |
| 6 | **6**† | [29](https://squaremath.org/cases/29.html) | [30](https://github.com/jlevy/squares/issues/1368) |
| 7 | 6–7† | [41](https://squaremath.org/cases/41.html) | [43](https://github.com/jlevy/squares/issues/1444) |
| 8 | 6–8† | [55](https://squaremath.org/cases/55.html) | [58](https://github.com/jlevy/squares/issues/1485) |
| 9 | 6–8 | [72](https://squaremath.org/cases/72.html) · [Certificate](../verification/external/grid-deficiency/data/72.txt) | [75](finite-square-packing.md#six-deletions-from-a-square-grid) |
| 10 | 7–9† | [90](https://squaremath.org/cases/90.html) | [93](https://github.com/jlevy/squares/issues/1486) |
| 11 | 7–10 | [110](https://squaremath.org/cases/110.html) | [114](finite-square-packing.md#seven-deletions-from-a-square-grid) |
| 12 | 7–11 | [132](https://squaremath.org/cases/132.html) | [137](finite-square-packing.md#seven-deletions-from-a-square-grid) |
| 13 | 8–11† | [157](https://squaremath.org/cases/157.html) · [Certificate](../verification/external/steps/data/157.txt) | [161](https://github.com/jlevy/squares/issues/1561) |
| 14 | 8–12† | [183](https://squaremath.org/cases/183.html) | [188](https://github.com/jlevy/squares/issues/1549) |
| 15 | 8–13† | [211](https://squaremath.org/cases/211.html) | [217](https://github.com/jlevy/squares/issues/1486) |
| 16 | 8–14† | [241](https://squaremath.org/cases/241.html) | [248](https://github.com/jlevy/squares/issues/1444) |
| 17 | 9–15 | [273](https://squaremath.org/cases/273.html) | [280](finite-square-packing.md#nine-deletions-from-a-square-grid) |
| 18 | 9–15 | [308](https://squaremath.org/cases/308.html) · [Certificate](../verification/external/steps/data/308.txt) | [315](finite-square-packing.md#nine-deletions-from-a-square-grid) |
| 19 | 9–16 | [344](https://squaremath.org/cases/344.html) · [Certificate](../verification/external/grid-deficiency/data/344.txt) | [352](finite-square-packing.md#nine-deletions-from-a-square-grid) |
| 20 | 9–17 | [382](https://squaremath.org/cases/382.html) · [Certificate](../verification/external/grid-deficiency/data/382.txt) | [391](finite-square-packing.md#nine-deletions-from-a-square-grid) |
| 21 | 9–17 | [423](https://squaremath.org/cases/423.html) · [Certificate](../verification/external/steps/data/423.txt) | [432](finite-square-packing.md#nine-deletions-from-a-square-grid) |
| 22 | 9–18 | [465](https://squaremath.org/cases/465.html) · [Certificate](../verification/external/grid-deficiency/data/465.txt) | [475](finite-square-packing.md#nine-deletions-from-a-square-grid) |
| 23 | 9–18 | [510](https://squaremath.org/cases/510.html) · [Certificate](../verification/external/grid-deficiency/data/510.txt) | [520](finite-square-packing.md#nine-deletions-from-a-square-grid) |
| 24 | 9–19 | [556](https://squaremath.org/cases/556.html) · [Certificate](../verification/external/grid-deficiency/data/556.txt) | [567](finite-square-packing.md#nine-deletions-from-a-square-grid) |
| 25 | 9–20 | [604](https://squaremath.org/cases/604.html) · [Certificate](../verification/external/grid-deficiency/data/604.txt) | [616](finite-square-packing.md#nine-deletions-from-a-square-grid) |
| 26 | 9–20 | [655](https://squaremath.org/atlas-data/meta.json) · [Certificate](../verification/external/grid-deficiency/data/655.txt) | [667](finite-square-packing.md#nine-deletions-from-a-square-grid) |

### Reported equalities

The [SquareMath staircase](https://squaremath.org/asymptotics.html) separates verified lower bounds from constructions. The table here also includes the reports below. The dagger tracks which results the bounds depend on, regardless of the project’s review status. In a marked row, omitting the report raises the forcing count by one and lowers the left endpoint by one. The strict packing stays the same.

| Grid side | Report used | Count that suffices independently |
| --- | --- | --- |
| 4 | [Juneyoung Lee, 12 tiles](https://github.com/jlevy/squares/issues/1142) | [13](https://squaremath.org/cases/13.html) |
| 6 | [Joost de Winter, 30](https://squaremath.org/result/t-464.html) | [31](https://squaremath.org/cases/31.html) |
| 7, 16 | [Poojan Vachharajani, 43 and 248](https://github.com/jlevy/squares/issues/1444) | [44](https://squaremath.org/cases/44.html) and [249](https://squaremath.org/result/t-439.html) |
| 8, 10 | De Winter, [58](https://squaremath.org/result/t-576.html) and [93](https://squaremath.org/result/t-577.html) | [59](https://squaremath.org/cases/59.html) and [94](https://squaremath.org/cases/94.html) |
| 13–15 | De Winter, [161](https://github.com/jlevy/squares/issues/1561), [188](https://github.com/jlevy/squares/issues/1549) and [217](https://squaremath.org/result/t-578.html) | [162 and 189](finite-square-packing.md#seven-deletions-from-a-square-grid), [218](https://squaremath.org/result/t-439.html) |

**Verification.** The [table check](verification.md#grid-deficiency-tables) recomputes the intervals and the figure. The [saved rational packings](../verification/external/grid-deficiency/README.md) certify the upper endpoints at sides 9, 13 and 18–26 offline. In particular, [Ender Bailey’s construction](https://github.com/jlevy/squares/issues/1467) of 72 squares proves $D(9)\le9$. It rules out $K(9)=9$.

### Guarantees for larger grids

Each row applies at **every** side from its starting side onward. The dagger marks a range that uses reported results, including any [external results beyond the table](projects.md#nine-and-ten-deletions). The unmarked local cases use Lean and external checks. No step assumes that $c^\ast(k)$ is nondecreasing.

| Grid sides | Guaranteed lower bound | How the range is covered |
| --- | --- | --- |
| $k\ge6$† | $c^\ast(k)\ge6$ | [30, 43 and 58](#reported-equalities) at sides 6–8, then [six deletions from 9](finite-square-packing.md#six-deletions-from-a-square-grid) |
| $k\ge10$† | $c^\ast(k)\ge7$ | [93](https://github.com/jlevy/squares/issues/1486) at side 10, [local certificates at 11–14](finite-square-packing.md#seven-deletions-from-a-square-grid), [de Winter at 15–18](https://squaremath.org/result/t-439.html) and [Vachharajani from 19](https://github.com/jlevy/squares/issues/1331) |
| $k\ge13$† | $c^\ast(k)\ge8$ | [161, 188, 217 and 248](#reported-equalities) at sides 13–16, [local certificates at 17–21](finite-square-packing.md#eight-deletions-from-a-square-grid) and [cited results from 22](finite-square-packing.md#combined-range) |
| $k\ge17$† | $c^\ast(k)\ge9$ | [Local certificates at 17–26](finite-square-packing.md#nine-deletions-from-a-square-grid), [de Winter at 27–31](https://github.com/jlevy/squares/issues/1512) and [asa.jp from 32](https://squaremath.org/result/t-548.html) |
| $k\ge40$† | $c^\ast(k)\ge10$ | De Winter at [40](https://github.com/jlevy/squares/issues/1500) and [41](https://github.com/jlevy/squares/issues/1496), then [asa.jp from 42](https://squaremath.org/result/t-555.html) |

The last four rows also give [nine through twelve cubic deletions](cubic-asymptotics.md#nine-through-twelve-deletions-from-a-cubic-grid). An individual planar equality gives the cubic interval at that side independently of the rest of the range.

For an upper bound, start at $c^\ast(1)=0$ and apply the [22-step bound](#twelve-steps-and-a-reusable-corner) with $r=k-1$. This gives $c^\ast(k)\le k-4$ for $k\ge23$. The [423-tile](../verification/external/steps/data/423.txt) and [465-tile](../verification/external/grid-deficiency/data/465.txt) packings give the same inequality at sides 21 and 22, respectively.

The [two-orientation construction](orientations.md#deleting-tiles-from-the-grid) gives $D(k)\le\lfloor4\sqrt{2k}+2\rfloor$ for every $k\ge1$. Combining these estimates with [Hosono’s uniform upper bound, Theorem 1](https://github.com/jlevy/squares/issues/1249) gives

```math
c^\ast(k)\le\min\left\lbrace k-4,\;\left\lfloor4\sqrt{2k}+1\right\rfloor,\;\left\lceil25k^{3/8}\right\rceil-2\right\rbrace
\qquad(k\ge21).
```

At $k=1000$ the three terms are $996$, $179$ and $332$. The middle term gives the smallest bound here. Hosono’s bound eventually wins because $3/8<1/2$.

**Verification.** [Lean](../SquarePacking/Deficiency/Thresholds/Deletions.lean) proves the threshold deductions with explicit inputs for the cited results and the [local checks](finite-square-packing.md#verification). The [linear upper bound](../SquarePacking/Deficiency/Steps/Envelope.lean#L119) uses [Lean and computation](verification.md#twelve-steps). The [square-root upper bound](../SquarePacking/Finite/Goebel/Compression.lean#L114) is entirely in Lean. Hosono’s bound is a cited theorem valid from $k=2$.

## Fixed deletion thresholds

[General theory](../papers/fixed-deletion-thresholds-in-square-packing.pdf) · [LaTeX](../papers/fixed-deletion-thresholds-in-square-packing.tex) · [Inverse limit](../papers/the-limiting-grid-deficiency-in-square-packing.pdf#page=39) · [Mean gap](../papers/the-limiting-grid-deficiency-in-square-packing.pdf#page=40) · [Lean and inputs](verification.md#fixed-deletion-thresholds)

Fix the number $d$ of deleted tiles. How large must the grid be for these deletions to leave the required side unchanged **from then on**?

Let $K(d)$ be the least positive integer $K$ with $K^2>d$ such that $s(k^2-d)=k$ for every integer $k\ge K$. Such a threshold exists because $c^\ast(k)$ tends to infinity. In particular, $K(0)=1$.

For $k^2>d$ we have $s(k^2-d)=k$ exactly when $d\le c^\ast(k)$. A single packing with $s(j^2-d)<j$ forces $K(d)\ge j+1$. An upper bound needs a proof for **all** subsequent grids.

| Deletions $d$ | $K(d)$ | Obstruction to starting earlier | Sufficient range |
| ---: | ---: | --- | --- |
| 1, 2 | **2** | $1^2\le d$ | [Two squares require side two](https://squaremath.org/cases/2.html), then use the next row |
| 3 | **3** | $s(1)<2$ | [Six squares at side three](https://doi.org/10.37236/1631), [13 at four](https://squaremath.org/cases/13.html), then use the five-deletion result |
| 4 | **4**† | [5 fit below 3](https://squaremath.org/cases/5.html) | [12 at side four](#reported-equalities), then the next row |
| 5 | **5** | [11 fit below 4](https://squaremath.org/cases/11.html) | [20](https://squaremath.org/cases/20.html), [31](https://squaremath.org/cases/31.html), [44](https://squaremath.org/cases/44.html) and [59](https://squaremath.org/cases/59.html) force sides 5–8, then [six deletions](#guarantees-for-larger-grids) |
| 6 | **6**† | [19 fit below 5](https://squaremath.org/cases/19.html) | [All sides from 6](#guarantees-for-larger-grids) |
| 7 | 7–10† | [29 fit below 6](https://squaremath.org/cases/29.html) | [All sides from 10](#guarantees-for-larger-grids) |
| 8 | 8–13† | [41 fit below 7](https://squaremath.org/cases/41.html) | [All sides from 13](finite-square-packing.md#combined-range) |
| 9 | 10–17† | [72 fit below 9](../verification/external/grid-deficiency/data/72.txt) | [All sides from 17](finite-square-packing.md#nine-deletions-from-a-square-grid) |
| 10 | 11–40† | [90 fit below 10](https://squaremath.org/cases/90.html) | [All sides from 40](#guarantees-for-larger-grids) |
| 11 | 12–6800 | [110 fit below 11](https://squaremath.org/cases/110.html) | [Two-angle argument](#an-explicit-deletion-bound-for-every-grid) |
| 12 | 14–8400 | [157 fit below 13](../verification/external/steps/README.md#finite-inputs) | [Two-angle argument](#an-explicit-deletion-bound-for-every-grid) |
| 13 | 15–10500 | [183 fit below 14](https://squaremath.org/cases/183.html) | [Two-angle argument](#an-explicit-deletion-bound-for-every-grid) |

**Why six is exact.** Deleting six cells from the side-five grid leaves 19 squares, which fit below five. The [three reports](#reported-equalities) for 30, 43 and 58 supply sides six through eight. The independent theorem from side nine covers every later grid. This proves [both directions of $K(6)=6$](../SquarePacking/Deficiency/Thresholds/Deletions.lean#L24) under those inputs.

**What would settle the upper endpoint for nine?** The [72-square packing](https://squaremath.org/cases/72.html) gives [the lower bound $K(9)\ge10$](../SquarePacking/Deficiency/Thresholds/Deletions.lean#L51). Given the range from side 17, $K(9)=17$ exactly when $s(247)<16$. If $s(247)=16$, the guarantee also holds from side 16.

**Without the marked reports.** The independent upper bounds for $K(4),K(6),K(7),K(8)$ are $5,9,11,17$, respectively. The local nine-deletion proof covers 17–26. For the infinite ranges, the [two-angle test](#an-explicit-deletion-bound-for-every-grid) gives $K(9)\le4030$ and $K(10)\le5300$ independently of the reports. The same test gives the bounds for 11–13 in the table.

### The last failure

For $d\ge1$, the last side where the guarantee fails is exactly $K(d)-1$. Count the invalid sides $k^2\le d$ as failures too, since $D(k)\le k^2$. This gives two ways to read the same information.

```math
K(d)=1+\max\lbrace k\ge1:D(k)\le d\rbrace,
\qquad K(d)\le k\iff d\le\min_{n\ge k}c^\ast(n).
```

Thus $K$ is nondecreasing even if $c^\ast$ sometimes decreases. The [inverse law](../SquarePacking/Deficiency/Thresholds/Basic.lean#L78) recovers the smallest value of $c^\ast$ on each tail.

### Explicit bounds on the starting side

At the first guaranteed side $m=K(d)$ we have $d+1\le D(m)$. The [two-orientation construction](../SquarePacking/Finite/Goebel/Compression.lean#L114) gives $D(m)\le4\sqrt{2m}+2$. For $d\ge1$ this yields the [fully formalized bound](../SquarePacking/Deficiency/Thresholds/Explicit.lean#L27)

```math
K(d)\ge\left\lceil\frac{(d-1)^2}{32}\right\rceil.
```

The [three-orientation construction](orientations.md#strict-compression) gives a second [fully formalized lower bound](../SquarePacking/Deficiency/Thresholds/Three.lean#L17). Set $u=d+1$. Solving $u\le20t^2$ and $u\le15.24t^2+54t$ at $t=K(d)^{1/5}$ gives

```math
K(d)\ge\max\left\lbrace
\left\lceil (u/20)^{5/2}\right\rceil,
\left\lceil\left(\frac{\sqrt{675^2+9525u}-675}{381}\right)^5\right\rceil
\right\rbrace.
```

[Hosono’s Theorem 1](https://github.com/wand125/square-packing/blob/b4ed315701592dab2b5013aa07f6d749369dcd5d/problems/square-deficiency/PAPER.md) gives $D(m)<25m^{3/8}$. In the other direction the [two-angle argument](#an-explicit-deletion-bound-for-every-grid) rules out compression on every grid from a specified side onward. Together they give

```math
\left\lfloor\left(\frac{d+1}{25}\right)^{8/3}\right\rfloor+1
\le K(d)\le\left\lceil\frac{a}{2}d^{8/3}\right\rceil,
\qquad
a=\begin{cases}
23 & 1\le d\le100,\\
19 & d\ge101.
\end{cases}
```

The strict inequality matters. At $d=199$ the power inside the floor is exactly $256$, so this argument rules out starting at $256$. The quadratic bound is strongest here. At $10,000$ deletions three orientations more than double the quadratic lower bound, and Hosono’s estimate gives the largest value.

| Deletions $d$ | Quadratic lower bound | Three-orientation lower bound | Hosono lower bound | Two-angle upper bound |
| ---: | ---: | ---: | ---: | ---: |
| 101 | 313 | 59 | 43 | 2,101,748 |
| 199 | 1,226 | 317 | 257 | 12,823,261 |
| 1,000 | 31,188 | 17,722 | 18,764 | 950,000,000 |
| 10,000 | 3,124,376 | 7,808,875 | 8,688,453 | 440,950,939,194 |

**Verification.** [Lean proves the conversions](../SquarePacking/Deficiency/Thresholds/Explicit.lean) and the [table checker](../verification/external/grid-deficiency/README.md) verifies the rounding. The last two columns use different inputs. Hosono’s estimate is cited. The upper bound uses the [partially formalized two-angle proof](verification.md#effective-deficiency). From $d=101$ the Fourier estimate and the triangle check suffice.

### Combining last failures

For positive deletion counts $d,e$ we have

```math
K(d+e)\ge K(d)+K(e)-2.
```

Take the last failing sides $i=K(d)-1$ and $j=K(e)-1$. If both are at least two, the [corner overlap](#twelve-steps-and-a-reusable-corner) gives $D(i+j-1)\le D(i)+D(j)\le d+e$. So the combined guarantee must start at side $i+j$ or later. If either side is one, monotonicity suffices. Equality at $d=e=1$ follows from $K(1)=K(2)=2$. [Lean](../SquarePacking/Deficiency/Thresholds/Propagation.lean#L58) uses the corner check. [Sharpness](../SquarePacking/Deficiency/Thresholds/Finite.lean#L51) also uses six deletions and the [cited six-square theorem](verification.md#fixed-deletion-thresholds).

More generally, if $D(k+r)\le D(k)+h$ for every $k\ge1$, apply it at $k=K(d)-1$ to get $K(d+h)\ge K(d)+r$. The [interval bounds](#twelve-steps-and-a-reusable-corner) give $K(d+h)\ge K(d)+h-1$ for $d,h\ge1$. In particular, $K(d)\ge d$ and no value occurs three times in succession.

**One packing, infinitely many bounds.** The [510-square packing](../verification/external/grid-deficiency/data/510.txt) gives $D(23)\le19$, hence $K(19)\ge24$. Each further 19 deletions add at least 22 to the starting side. Thus $K(19j)\ge22j+2$ for $j\ge1$, for example $K(38)\ge46$. Using whole blocks of 18 or 19 and the general bound for the remainder gives

```math
K(d)\ge d+1+\max\bigl(2\lfloor d/18\rfloor,3\lfloor d/19\rfloor\bigr)
\qquad(d\ge12).
```

The [proof](../SquarePacking/Deficiency/Thresholds/Finite.lean#L85) starts with the 157-square packing for $12\le d<18$. The table also gives the displayed inequality for $d=10,11$.

**A second route to 58 squares.** If 58 fit below side eight, then $D(8)\le6$. Moving one, two or three steps gives $D(9)\le8$, $D(10)\le9$ and $D(11)\le10$. Thus any one of $s(73)=9$, $s(91)=10$ or $s(111)=11$ would [imply $s(58)=8$](../SquarePacking/Deficiency/Thresholds/Finite.lean#L109) independently of [de Winter’s report](https://github.com/jlevy/squares/issues/1485).

### Growth and limits of the starting side

Fixing the deletion count reverses the exponent. The [sharp lower bound](#the-limiting-grid-deficiency) alone gives $\limsup_{d\to\infty} K(d)/d^{8/3}\le9/32768$. With [Hosono’s upper estimate](#upper-coefficient) we get the matching lower limit, hence

```math
K(d)\sim C_\ast^{-8/3}d^{8/3}=\frac{9}{32768}d^{8/3}.
```

The [threshold paper](../papers/fixed-deletion-thresholds-in-square-packing.pdf#page=7) derives each direction from its own bound on the grid deficiency. For a specified $d$, use the [finite bounds](#explicit-bounds-on-the-starting-side).

**How the inverse works.** For every $A>0$,

```math
\lim_{k\to\infty}\frac{c^\ast(k)}{k^{3/8}}=A
\quad\Longleftrightarrow\quad
\lim_{d\to\infty}\frac{K(d)}{d^{8/3}}=A^{-8/3}.
```

The same [equivalence holds for $D(k)$](../SquarePacking/Deficiency/Thresholds/Limits.lean#L124) since the difference after normalization is $k^{-3/8}$. Setting $A=C_\ast$ gives the formula above.

For the forward implication, let $m=K(d)$. The last failure and the first guaranteed side give $c^\ast(m-1)<d\le c^\ast(m)$. Dividing by $m^{3/8}$ squeezes $d/m^{3/8}$ to $A$.

The reverse implication needs some geometry. The inverse sees only the minimum on each tail, so it can miss large values of $c^\ast(k)$. Put $d=c_{\min}(k)\ge1$, $i=K(d)-1$ and $\Delta_d=K(d+1)-K(d)$. Then $K(d)\le k<K(d+1)$, so $1\le k-i\le\Delta_d$. Joining the last failing board at $i$ to a board of side $k-i$ gives

```math
0\le c^\ast(k)-d\le D(k-i)\le B\Delta_d^{3/8}
```

for an absolute $B$. If $K(d)/d^{8/3}$ converges, then $K(d+1)/K(d)\to1$. This ratio condition alone makes $\Delta_d=o(K(d))$, so the [difference above the tail minimum](../SquarePacking/Deficiency/Thresholds/Excursions.lean#L120) is $o(k^{3/8})$.

**Endpoint identities.** Even using just the [order bound](#the-cost-of-shrinking-a-perfectly-tiled-square) and the inverse law, the limit points of $X_d=K(d)/d^{8/3}$ fill a [closed interval](../SquarePacking/Deficiency/Thresholds/Limits.lean#L92). Its endpoints are

```math
\begin{aligned}
\limsup_{d\to\infty}X_d
  &=\left(\liminf_{k\to\infty}\frac{c^\ast(k)}{k^{3/8}}\right)^{-8/3},\\
\liminf_{d\to\infty}X_d
  &=\left(\limsup_{k\to\infty}\frac{c_{\min}(k)}{k^{3/8}}\right)^{-8/3}.
\end{aligned}
```

Only the second formula needs the tail minimum. Any eventual lower bound $c^\ast(k)\ge a k^{3/8}$ with $a>0$ passes unchanged to the tail minimum, so the two normalized lower limits agree. The interval fills in because $K$ is nondecreasing, so $X_{d+1}\ge(d/(d+1))^{8/3}X_d$. A downward crossing of any interior level misses it by a vanishing amount.

The first identity turns the [Lean lower bound for the grid](../SquarePacking/Deficiency/SharpLimit/Bounds.lean#L25) into the [upper bound for the threshold](../SquarePacking/Deficiency/SharpLimit/Bounds.lean#L38). For the other direction use $c_{\min}(k)\le c^\ast(k)$ and [Hosono’s estimate](#upper-coefficient). The two endpoints coincide at $9/32768$.

### Gaps between starting sides

Write $\Delta_d=K(d+1)-K(d)$. With [Hosono’s upper bound](verification.md#the-limiting-grid-deficiency), the [asymptotic formula](#growth-and-limits-of-the-starting-side) gives both the [consecutive ratio](../SquarePacking/Deficiency/SharpLimit.lean#L53) and the [mean of the scaled gaps](../SquarePacking/Deficiency/SharpLimit.lean#L59) in Lean.

```math
\frac{K(d+1)}{K(d)}\longrightarrow1,\qquad
\frac{1}{n}\sum_{d=1}^n\frac{\Delta_d}{d^{5/3}}\longrightarrow\frac{3}{4096}.
```

For the ratio, divide the two asymptotic formulas. For the mean, set $X_d=K(d)/d^{8/3}$ and $h_d=d((1+1/d)^{8/3}-1)$. Then

```math
\frac{\Delta_d}{d^{5/3}}=
d X_{d+1}-(d-1)X_d+h_d X_{d+1}-X_d.
```

The first two terms sum to $n X_{n+1}$. Since $h_d\to8/3$ and $X_d\to9/32768$, the mean tends to $(8/3)(9/32768)=3/4096$. This leaves the individual scaled gaps undetermined.

**Large additive gaps recur.** The [gap bound](../SquarePacking/Deficiency/Thresholds/Gaps.lean#L75) gives

```math
\limsup_{d\to\infty}\frac{\Delta_d}{d^{5/3}}
\ge \frac{8}{3}\limsup_{d\to\infty}X_d.
```

Indeed $(d+1)^{8/3}-d^{8/3}\ge(8/3)d^{5/3}$. If $\Delta_d\le a d^{5/3}$ eventually, summing gives $K(d)\le(3a/8)d^{8/3}+O(1)$.

With Hosono’s coefficient this gives [infinitely many gaps](../SquarePacking/Deficiency/Thresholds/Numerical.lean#L44) larger than $a d^{5/3}$ for each $a<3/4096$.

**Large relative jumps are sparse.** Fix $\varepsilon>0$ and let $J$ count the indices $m\le d<n$ with $K(d+1)\ge(1+\varepsilon)K(d)$. The product of all the ratios is $K(n)/K(m)$. Each ratio is at least one, so $(1+\varepsilon)^J\le K(n)/K(m)$. This gives the [finite bound](../SquarePacking/Deficiency/Thresholds/Jumps.lean#L32)

```math
J\le\frac{\log(K(n)/K(m))}{\log(1+\varepsilon)}.
```

The growth law bounds this count independently of $N$ on $[N,2N)$ and by $O_\varepsilon(\log N)$ on $[1,N)$. The [ratio limit](../SquarePacking/Deficiency/SharpLimit.lean#L53) strengthens this to finitely many such jumps for each fixed $\varepsilon>0$.

An [abstract example](../SquarePacking/Deficiency/Thresholds/Example.lean#L110) shows why the growth law alone cannot settle this. Even a nondecreasing, subadditive cost of order $k^{3/8}$ can have inverse thresholds that jump by a factor greater than $32$ at every positive power of eight. The first jump is from $8$ to $257$. These are values for the example alone.

**Verification.** The [order, inverse identities and general gap bounds](verification.md#fixed-deletion-thresholds) are entirely in Lean. The [threshold asymptotic](../SquarePacking/Deficiency/SharpLimit.lean#L42), [ratio](../SquarePacking/Deficiency/SharpLimit.lean#L53) and [mean](../SquarePacking/Deficiency/SharpLimit.lean#L59) use [one cited upper bound](verification.md#the-limiting-grid-deficiency).

## The jump in wasted space

Let $P(x)$ be the largest number of unit squares that fit at side $x$ and $W(x)=x^2-P(x)$ the uncovered area. Write $P(k^-)$ for the largest count that fits at **some** side strictly below $k$. Once that many tiles fit, they also fit at every larger side up to $k$. So $P(x)=P(k^-)$ throughout some interval immediately to the left of $k$.

```math
\lim_{x\uparrow k}W(x)=k^2-P(k^-)=D(k),\qquad W(k)=0.
```

For example, just below side three the area approaches nine while the tile count stays at five. At side three a complete grid fits. This explains the jump of four even though the change in side length can be arbitrarily small.

The [uniform waste bound](wasted-space.md#approaching-an-integer-from-below) applies throughout the half-unit interval below $k$, including sides where the tile count is still changing.

A [covering measure](covering-measures.md#strict-compression) of mass $k^2-d$ certifies $D(k)\ge d$. The [bounded-saving theorem](covering-measures.md#bounded-savings) limits this method. With all orientations tested, the largest such $d$ stays bounded as $D(k)$ grows.

**Verification.** Lean proves the [relation between the thresholds](../SquarePacking/Deficiency/Basic.lean#L189), the [constant tile count just below $k$](../SquarePacking/Deficiency/Basic.lean#L219) and the [left limit](../SquarePacking/Deficiency.lean#L32).

## The cost of shrinking a perfectly tiled square

Sungjoon Ryu proved a [lower bound of order $k^{1/3}$](https://doi.org/10.5281/zenodo.23213564) and [constructed smaller packings](https://doi.org/10.5281/zenodo.23278927) after $O(k^{3/8})$ deletions. Hakan Karakuş’s [matching lower bound](../papers/the-cost-of-shrinking-a-perfectly-tiled-square.pdf) shows that every packing needs at least a constant times $k^{3/8}$ deletions for large $k$.

**Why shrinking even one side costs tiles.** Suppose $N$ squares fit when we reduce the width of an integer $a\times b$ rectangle below $a$. A horizontal cut crossing opposite edges of a tile uses at least one unit of width. At most $a-1$ such crossings fit side by side. The same cut may also clip corners of tilted tiles. Combining a [count of crossings at many heights](../SquarePacking/Deficiency/ChordCounting.lean#L249) with a [bound on the squared tilts](../SquarePacking/Fourier/IntegerRigidity.lean#L13) of nearly aligned tiles gives $b\le C E^{8/3}$ for an absolute constant $C$, where $E=ab-N$ counts the missing tiles. Taking $a=b=k$ gives the exponent $3/8$.

**Why four orientations suffice.** The [four-orientation construction](../papers/how-many-orientations-does-strict-compression-need.pdf#page=6) aligns many rows along a single cut. A fourth angle lets the tiles along the walls absorb the rounding losses that would accumulate if each row were fitted separately. With [at most three orientations](orientations.md#strict-compression) the cost rises to order $k^{2/5}$.

**Verification.** Lean proves [both directions of the growth law](../SquarePacking/Deficiency/Asymptotics.lean#L33) $c^\ast(k)=\Theta(k^{3/8})$. The [lower bound](../SquarePacking/Deficiency.lean#L23) allows arbitrary rotations. For the upper bound, any packing of $n$ tiles below side $k$ gives $D(k)\le k^2-n$. Applying this to the [four-orientation construction](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L33) gives the [explicit bound](../SquarePacking/Deficiency/Asymptotics.lean#L23) $D(k)\le 18000k^{3/8}$ for $k\ge10^{32}$. Lean also proves the bounds for packings with [three](../SquarePacking/WastedSpace/CompressionAngles/Three.lean#L56) and [four orientations](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78).

[Lower-bound paper](../papers/the-cost-of-shrinking-a-perfectly-tiled-square.pdf) · [LaTeX](../papers/the-cost-of-shrinking-a-perfectly-tiled-square.tex) · [Orientation counts](orientations.md#strict-compression) · [Consequences for cubes](cubic-asymptotics.md#the-shell-construction-and-strict-compression)

## Rectangle deficiency

How much does it cost to shorten **at least one side** of an integer $a\times b$ grid if neither side may grow? On a $1\times b$ grid, shortening the width forces us to remove every tile. Shortening the height costs just one.

Write $D_x(a,b)$ for the fewest deletions that permit width below $a$ at height at most $b$. Under [Evan Daniel’s rectangle convention](../vendor/evand/Sqpack/Conjectures.lean#L214), we can choose the cheaper direction. The first successful deletion count and the last count that still forces both original dimensions satisfy

```math
D_{\mathrm{rect}}(a,b)=\min\lbrace D_x(a,b),D_x(b,a)\rbrace
=c_{\mathrm{rect}}^\ast(a,b)+1.
```

**Uniform theorem.** The shorter side $m=\min(a,b)$ determines the leading term. As $m\to\infty$,

```math
D_{\mathrm{rect}}(a,b)\sim c_{\mathrm{rect}}^\ast(a,b)
\sim\kappa m^{3/8},\qquad \kappa=\frac{32}{18^{3/8}}=10.824872479\ldots
```

For every $\varepsilon>0$, one threshold on $m$ puts **both** counts divided by $m^{3/8}$ within $\varepsilon$ of $\kappa$, however fast the longer side grows. The [sharp lower bound](../SquarePacking/Deficiency/Rectangle/Directional.lean#L43) is entirely in Lean. The [matching limit](../SquarePacking/Deficiency/Rectangle/Uniform.lean#L34) uses [one band of Hosono’s construction](verification.md#the-right-band-estimate). Lean also proves the [upper and lower bounds up to constant factors](../SquarePacking/Deficiency/Rectangle.lean#L64) without that input.

[Sharp grid deficiency in rectangles](../papers/sharp-grid-deficiency-in-rectangles.pdf) · [LaTeX](../papers/sharp-grid-deficiency-in-rectangles.tex) · [Lean examples](lean.md#rectangle-deficiency) · [Verification by claim](verification.md#sharp-rectangle-deficiency)

### Shortening the width

Fix the height $k$ and let $n$ be the width. [Appending upright columns](../SquarePacking/Deficiency/Rectangle/Padding.lean#L53) preserves the number of deletions, so $D_x(n,k)$ cannot increase as $n$ grows. A lower bound on squares alone would therefore leave open how much a very long row could save.

The [width estimate](../SquarePacking/Deficiency/Rectangle.lean#L24) gives $D_x(n,k)\gtrsim k^{3/8}$ for all positive integers $n,k$. The [sharp lower bound](../SquarePacking/Deficiency/Rectangle/Directional.lean#L22) also holds for **every positive width**. For any $c<\kappa$, once $k$ is sufficiently large,

```math
D_x(n,k)>c k^{3/8}\qquad(n\ge1).
```

**Why two walls suffice.** For $n<k$, append columns to reach width $k$. A lower bound at that width also holds at the original width. Now suppose $n\ge k$. A horizontal line in a packing of width strictly below $n$ can cross at most $n-1$ tiles through opposite faces. The rest of the line passes through corners or gaps.

Suppose at most $Ck^{3/8}$ deletions suffice along a sequence with $k\to\infty$. Outside a set of heights of length $o(k)$, [one dividing column per row](../SquarePacking/Deficiency/Rectangle/Passages.lean#L41) splits the row into two parts, each passing through essentially every vertical offset modulo one. The proof [bounds the total tilt in terms of height and waste](../SquarePacking/Deficiency/Rectangle/Projection.lean#L19) to control the errors independently of $n$.

These horizontal passages suffice to test the bottom and top walls. The [four walls together](#the-limiting-grid-deficiency) have a budget of four, so one of the two tested walls has cost $w\le2$. The [wall inequality](../SquarePacking/Deficiency/Wall.lean#L81) gives $Cw\ge 2\kappa$. Hence $C\ge\kappa$. Applying the bound in each direction gives the lower estimate in terms of the shorter side.

### One band for an upper bound

[Hosono’s square construction](https://github.com/wand125/square-packing/blob/b4ed315701592dab2b5013aa07f6d749369dcd5d/problems/square-deficiency/PAPER.md#the-frame) places one band on the right and another above an upright grid. To shorten just the width, [keep the right band and extend the grid to full height](../papers/sharp-grid-deficiency-in-rectangles.pdf#page=2). Only the two ends of that band contribute to the loss.

The [nominal band width](../SquarePacking/Deficiency/Rectangle/Scales.lean#L142) is $p(k)\sim(18^{-1/8}/\sqrt2)k^{5/8}$. At any width $n\ge p(k)$, add $n-p(k)$ upright columns. From the [band packing and loss at one end](verification.md#the-right-band-estimate), Lean derives

```math
D_x(n,k)\le\kappa k^{3/8}+O(k^{7/20})\qquad(n\ge p(k)).
```

Together these estimates give [$D_x(n,k)\sim\kappa k^{3/8}$ uniformly for $n\ge p(k)$](../SquarePacking/Deficiency/Rectangle/Uniform.lean#L22). To recover the rectangle theorem, take the shorter side $m$ as the height. The width is at least $m$, so the band fits for all sufficiently large $m$.

### Shrinking one side of a square

On a $k\times k$ grid, either choice of side costs $d(k)=D_x(k,k)=D_{\mathrm{rect}}(k,k)$. Requiring [both sides to shrink](wasted-space.md#two-sided-rectangle-waste) costs $D(k)$, since a rectangle with both sides below $k$ fits in a smaller square. The [square coefficient](#the-limiting-grid-deficiency) is $2\kappa$. Testing the other two walls as well doubles the leading cost.

```math
d(k)\sim\kappa k^{3/8},\qquad
\frac{d(k)}{D(k)}\to\frac12,\qquad
\frac{c_{\mathrm{rect}}^\ast(k,k)}{c^\ast(k)}\to\frac12.
```

The [diagonal limit](../SquarePacking/Deficiency/Rectangle/Diagonal.lean#L20) uses the same right band. The [two ratios](../SquarePacking/Deficiency/Rectangle/Ratio.lean#L34) additionally use [Hosono’s Theorem 2](verification.md#the-limiting-grid-deficiency) for the ordinary square upper bound.

### What changes as the rectangle gets longer?

- **Which side shrinks first?** Fix $\delta>0$. For all sufficiently large $b$ and every $a\ge(1+\delta)b$, [padding](../SquarePacking/Deficiency/Rectangle/Padding.lean#L69) and the diagonal limit give $D_x(a,b)\le d(b)<d(a)\le D_x(b,a)$. At the first successful deletion count, the width can shrink and [the full height is necessary](../SquarePacking/Deficiency/Rectangle/Diagonal.lean#L87).
- **How much can extra columns save?** The [uniform limit with the band estimate](../SquarePacking/Deficiency/Rectangle/Uniform.lean#L66) applies simultaneously at $(a,k)$ and $(k,k)$. As $k\to\infty$, the difference in their deletion thresholds is $o(k^{3/8})$ uniformly over all $a\ge k$.
- **What if the height stays fixed?** For fixed $b$, the nonincreasing sequence of positive integers $D_x(a,b)$ eventually reaches its minimum as $a$ grows. Meanwhile $D_x(b,a)$ tends to infinity. Thus $D_{\mathrm{rect}}(a,b)$ [stabilizes at $\min_{w\ge1}D_x(w,b)$](../SquarePacking/Deficiency/Rectangle.lean#L117), and [$c_{\mathrm{rect}}^\ast(a,b)$ stabilizes](../SquarePacking/Deficiency/Rectangle.lean#L133) one below it. This proof needs no cited estimate.

## An explicit deletion bound for every grid

The growth rate alone does not tell us how many tiles we can remove from a particular board. The two-angle argument gives a bound for every integer $k\ge2$.

```math
c^\ast(k)\ge\left\lfloor(2k/23)^{3/8}\right\rfloor
\ge\left\lfloor\tfrac25 k^{3/8}\right\rfloor.
```

For an integer $d\ge1$, the first floor guarantees $s(k^2-d)=k$ whenever $23^3d^8\le (2k)^3$. From $d=101$ the [test for the starting side](#explicit-bounds-on-the-starting-side) improves $23$ to $19$. For smaller $d$ a direct calculation can also improve the starting side.

| Deletions $d$ | First $k$ from the floor | Sufficient $k$ by direct calculation |
| ---: | ---: | ---: |
| 9 | 4031 | 4030 |
| 10 | 5338 | 5300 |
| 11 | 6883 | 6800 |
| 12 | 8680 | 8400 |
| 13 | 10746 | 10500 |

For $14\le d\le100$ the [direct checks](../verification/external/effective/README.md) apply from $k=\lfloor Fd^{8/3}\rfloor$ inclusive. The multiplier $F$ is $11.5$ for $14$–$15$, $10$ for $16$–$17$ and $9.5$ for $18$–$100$. The [side calculator](../verification/external/interpolation/README.md#calculate-a-lower-bound) uses these same cutoffs.

These starting sides describe this particular argument. For nine and ten deletions the [specialized arguments](#guarantees-for-larger-grids) give sufficient sides 17 and 40 with the cited reports.

**For very large grids**, the [growing area correction](finite-square-packing.md#a-growing-area-correction) gives another explicit bound. Write $k=K-1$. When the correction reaches the number of deletions, the grid cap forces side $K$. In particular, the [last Fourier estimate](../papers/a-growing-area-correction-for-square-packing.pdf#page=18) gives

```math
c^\ast(K)\ge\left\lfloor((K-1)/2)^{3/8}\right\rfloor
\qquad(K\ge 3\cdot10^{24}+1).
```

The [Lean deduction](../SquarePacking/Finite/Growth/Refinements.lean#L88) uses the [manuscript estimates and exact numerical checks](verification.md#a-growing-area-correction).

**Why two angles?** The proof uses one tilt threshold to discard horizontal lines and a second to estimate the remaining tilt energy. At nine deletions, [comparing two disk radii](../SquarePacking/Deficiency/Effective/Projection.lean#L73) around the same tile centers tightens the projection bound. Above 100 deletions a [Fourier estimate](../SquarePacking/Deficiency/Effective/Tail.lean#L101) controls the energy at all larger scales.

**Verification.** Partial Lean. The [final deduction](../SquarePacking/Deficiency/Effective/Bound.lean#L104) uses [exact scalar checks](../verification/external/effective/README.md) and geometric and analytic reductions proved in the paper. For two through eight deletions it also invokes [asa.jp’s theorem after Poojan Vachharajani](https://github.com/jlevy/squares/issues/1399) for $k\ge24$. The floor first reaches two at $k=74$. The [direct calculation for nine](../SquarePacking/Deficiency/Effective/Bound.lean#L45) is independent of that citation.

[Paper](../papers/two-angle-thresholds-for-square-deficiency.pdf) · [LaTeX](../papers/two-angle-thresholds-for-square-deficiency.tex) · [Inputs to the proof](verification.md#effective-deficiency)

## Twelve steps and a reusable corner

If a small board can shrink, how much does that help on a larger one? A packing below side $t$ gives a bound on the increase over **every** interval of length $r\ge t-1$, regardless of the starting side $k$.

The last column applies the [last failure argument](#combining-last-failures) for every $d\ge1$.

| Interval length | Upper bound on $c^\ast(k+r)-c^\ast(k)$ | Packing used | Consequence for $K$ |
| --- | --- | --- | --- |
| $r\ge1$ | $r+1$ | $D(1)=1$ | $K(d+r+1)\ge K(d)+r$ |
| $r\ge12$ | $r$ | [Joost de Winter’s 157 squares](https://squaremath.org/cases/157.html) give $D(13)\le12$ | $K(d+12)\ge K(d)+12$ |
| $r\ge17$ | $r-1$ | [Evan Daniel’s 308 squares](https://squaremath.org/cases/308.html) give $D(18)\le16$ | $K(d+16)\ge K(d)+17$ |
| $r\ge20$ | $r-2$ | [Sergio Fernández Rubio’s 423 squares](https://squaremath.org/cases/423.html) give $D(21)\le18$ | $K(d+18)\ge K(d)+20$ |
| $r\ge22$ | $r-3$ | [Sergio Fernández Rubio’s 510 squares](https://squaremath.org/cases/510.html) give $D(23)\le19$ | $K(d+19)\ge K(d)+22$ |

For example, every 17 consecutive steps contain at least one step where $c^\ast$ stays the same or decreases. Otherwise its increase would be at least 17, while the 308-square packing limits it to 16.

**Reusing the corner.** Removing at most one tile [clears a half-by-one rectangle](../SquarePacking/Deficiency/Steps/Corner.lean#L224) at a corner. A tilted column and a shifted upright tile let us add a border while leaving the same opening at the next side length. We pay for the initial deletion only once. For $2\le t\le r$, [extend the board](../SquarePacking/Deficiency/Steps/Join.lean) from $t$ to $r$ and join it to the board of side $k$. For $t=r+1$, [overlap the boards](../SquarePacking/Deficiency/Steps/Overlap.lean) in a unit square and remove at most one tile between them. The proof treats $k=1$ separately.

Minimizing over the starting grid size $i$ gives, for all integers $k,r\ge1$,

```math
c^\ast(k+r)-c^\ast(k)\le F(r+1),
\qquad F(j)=\min_{1\le i\le j}\bigl(D(i)+j-i\bigr).
```

**Why 22 steps?** The [510-tile packing](../verification/external/grid-deficiency/data/510.txt) fits strictly below side 23, so $D(23)\le23^2-510=19$. At $r=22$ the overlap construction allows $i=r+1=23$. The same choice of $i$ works for every longer interval, giving

```math
c^\ast(k+r)-c^\ast(k)\le F(r+1)\le19+(r+1)-23=r-3.
```

Thus the threshold increases by at most 19 over any 22 consecutive steps. The starting lengths in the table are sufficient and may admit improvements.

The envelope $F$ tracks the true cost to within one deletion. For every $j\ge1$,

```math
F(j+1)=\min\lbrace D(j+1),F(j)+1\rbrace,
\qquad 0\le D(j)-F(j)\le1.
```

The gap is sharp since $F(2)=2$ and $D(2)=3$.

**Verification.** Lean + computation. The [envelope](../SquarePacking/Deficiency/Steps/Envelope.lean#L59) and [increment bounds](../SquarePacking/Deficiency/Steps/Envelope.lean#L76) use [two geometric tests](../verification/external/steps/README.md#geometric-inputs) checked over the reals. Each of the four numerical improvements, including the [22-step bound](../SquarePacking/Deficiency/Steps/Envelope.lean#L113), requires one [rational packing](../verification/external/steps/README.md#finite-inputs). Feasibility suffices in each case.

[Paper and diagrams](../papers/twelve-steps-and-a-reusable-corner.pdf) · [LaTeX](../papers/twelve-steps-and-a-reusable-corner.tex) · [Run the checks](verification.md#twelve-steps)

## Deficiency coefficients

### The limiting grid deficiency

Write $a_k=D(k)/k^{3/8}$. Subtracting one deletion changes this ratio by $k^{-3/8}$, which tends to zero. Thus

```math
\lim_{k\to\infty}a_k
=\lim_{k\to\infty}\frac{c^\ast(k)}{k^{3/8}}
=C_\ast=\frac{64}{18^{3/8}}.
```

**What this means for a packing.** Fix $a\ge0$ and delete $\lfloor ak^{3/8}\rfloor$ tiles. For $a<C_\ast$, the [lower bound alone](../SquarePacking/Deficiency/SharpLimit.lean#L67) eventually leaves the minimum side at $k$. For $a>C_\ast$, the [upper bound](../SquarePacking/Deficiency/SharpLimit.lean#L77) eventually puts $D(k)$ at or below that deletion count. Since [comparison of eighth powers](../SquarePacking/Deficiency/SharpLimit.lean#L87) gives $21<C_\ast<22$, for all sufficiently large $k$ we have

```math
s(k^2-\lfloor21k^{3/8}\rfloor)=k,\qquad
s(k^2-\lfloor22k^{3/8}\rfloor)<k.
```

**Where the constant comes from.** Suppose a smaller square holds $k^2-D$ tiles with $D\le Ck^{3/8}$ along a sequence of growing grids. Put the packing back inside the integer square. Exactly $D$ units of area remain uncovered, however small the shortening was.

1. Track the vertical position of the rows modulo one along a horizontal section. The fraction of exceptional heights tends to zero. One [dividing column](../SquarePacking/Deficiency/OrderedCover.lean#L70) works for every later test. On **each** side of it the rows must pass through essentially every offset. The same holds with the axes exchanged.
2. Bound the cost of changing tilt in [both directions together](../SquarePacking/Deficiency/PhysicalWindows.lean#L28). This keeps the same uncovered area from paying twice. Each wall receives three nonnegative quantities $\ell,b,H$ for low tilts, intermediate tilts and changes between sampled tilts. The four costs $2\ell+2b+H$ sum to at most four.
3. Read the sampled tilts inward from the two exterior zeros. The [inequality for a list with a free endpoint](../SquarePacking/Deficiency/OpenList.lean) applies to both lists, omitting only the jump across the split. Optimizing the resulting estimate gives the [lower bound](../SquarePacking/Deficiency/Wall/Product.lean#L58) $(\ell b)^3 H^2\ge 2^{17}C^{-8}$ on every wall.

![Four walls have total cost at most four. On a wall of cost at most one, equality allocates three eighths each to low and intermediate tilts and two eighths to changes in tilt.](assets/four-wall-costs.svg)

**Why eight terms?** [Choose a wall](../SquarePacking/Deficiency/Wall/Budget.lean#L69) of cost at most one by averaging. Divide $2\ell$ and $2b$ into thirds and $H$ into halves to match the exponents in $\ell^3 b^3 H^2$. The eight terms have mean at most $1/8$. The arithmetic–geometric mean inequality gives $(2\ell/3)^3(2b/3)^3(H/2)^2\le(1/8)^8$. Combining this [upper bound](../SquarePacking/Deficiency/Wall/Budget.lean#L23) with the lower bound gives

```math
2^{17}C^{-8}\le (\ell b)^3 H^2\le \frac{3^6}{2^{28}},
\qquad C^8\ge\frac{2^{45}}{3^6}=C_\ast^8.
```

At $C=C_\ast$ every wall must cost at least one. Since their costs sum to at most four, [equality holds on all four walls](../SquarePacking/Deficiency/Wall.lean#L73), forcing $\ell=b=3/16$ and $H=1/4$ on each.

**Verification.** Lean proves [the lower bound on the liminf](../SquarePacking/Deficiency/WallSequence.lean#L66) directly from packings. For [the limit](../SquarePacking/Deficiency/SharpLimit.lean#L36) it takes the upper bound on the limsup supplied by [Hosono, Theorem 2 and §10](https://github.com/wand125/square-packing/blob/b4ed315701592dab2b5013aa07f6d749369dcd5d/problems/square-deficiency/PAPER.md). The limit requires no [signed-block refinement](#upper-coefficient) or [earlier numerical estimate](#earlier-lower-bounds).

[Paper](../papers/the-limiting-grid-deficiency-in-square-packing.pdf) · [LaTeX](../papers/the-limiting-grid-deficiency-in-square-packing.tex) · [Lean guide](lean.md#grid-deficiency) · [Verification](verification.md#the-limiting-grid-deficiency)

### Upper coefficient

Building on Ryu’s construction, [Hiroaki Hosono (wand125), Theorem 2 and §10](https://github.com/wand125/square-packing/blob/b4ed315701592dab2b5013aa07f6d749369dcd5d/problems/square-deficiency/PAPER.md) gives $c^\ast(k)\le64(\sqrt{2}/6)^{3/4}k^{3/8}+O(k^{7/20})$. The leading coefficient is $C_\ast$ and the normalized error is $O(k^{-1/40})$. This suffices for the limit. A separate [signed-block manuscript](../papers/square-packing-just-below-an-integer.pdf) proposes a smaller error term.

```math
D(k)\le\frac{64}{18^{3/8}}k^{3/8}+O(k^{1/3}),
\qquad a_k\le\frac{64}{18^{3/8}}+O(k^{-1/24}).
```

Reversing the main tilt lets two blocks meet directly. Varying the integer starting heights controls the accumulated rounding error along the walls. Optimizing the three parameters of this family gives the displayed coefficient. The [sharp lower bound](#the-limiting-grid-deficiency) rules out a smaller leading coefficient. The proposed error term bounds the excess above the leading term.

**Verification.** Partial Lean for the proposed refinement. Lean proves the [block counts and loss identities](../SquarePacking/Deficiency/Coefficients/Blocks.lean#L47). The [288 example blocks](../verification/external/coefficients/README.md#upper-bound) illustrate the geometry. Joining the blocks and bounding the cumulative rounding error remain manuscript arguments.

[Manuscript](../papers/square-packing-just-below-an-integer.pdf) · [LaTeX](../papers/square-packing-just-below-an-integer.tex)

### Limit points

The [limit above](#the-limiting-grid-deficiency) makes the interval of limit points a singleton. There is also an argument proving the interval property without either sharp coefficient estimate.

[Joining two compressed squares](../papers/square-packing-just-below-an-integer.pdf#page=2) loses at most one tile from the two connecting grids. Hence

```math
D(m+n)\le D(m)+D(n)+1\qquad(m,n\ge1).
```

Taking $n=1$ shows that $D(k)$ can increase by at most two in one step. An upward step of $a_k$ is therefore at most $2/(k+1)^{3/8}$. For any value strictly between the two endpoints, the sequence crosses it from below infinitely often. The overshoot tends to zero, so the crossing values approach it.

**Verification.** The [Lean proof of the interval theorem](../SquarePacking/Deficiency/Asymptotics.lean#L58) uses the [join inequality](../SquarePacking/Deficiency/Coefficients/Join.lean#L52) to control upward steps. The four-orientation construction gives [an eventual bound of 18,000 on $a_k$](../SquarePacking/Deficiency/Asymptotics.lean#L51), supplying the remaining hypothesis of the [crossing argument](../SquarePacking/Deficiency/Coefficients/Limits.lean#L45).

### Earlier lower bounds

The [sharp proof](#the-limiting-grid-deficiency) adapts the local estimates, concentration and phase recovery of [*Separating the two directions*, revision `67b915fc4a47`](https://github.com/Hakkush-07/square-packing/blob/67b915fc4a47e7d2af7c763e2f30c10cb22c62d8/papers/separating-the-two-directions-in-square-packing.tex). Its two-interval argument gives a stronger coefficient without the numerical recurrence or the middle-angle extension below. The proof status of each earlier method is recorded separately.

#### Lower coefficient

The earlier working manuscript *Separating the two directions in square packing* gives

```math
\liminf_{k\to\infty}a_k\ge
\left(\frac{54975581388800000}{2644666443}\right)^{1/8}
=8.21721907\ldots
```

In this earlier argument horizontal and vertical trajectories are followed separately, so a change of tilt is charged only once. Appendix P compares the tilts of nearby trajectories by recovering the vertical grid phase at both ends. With that comparison even the elementary estimate $8.04368209\ldots$ gives

```math
s\left(k^2-\left\lfloor8k^{3/8}\right\rfloor\right)=k
\qquad\text{for all sufficiently large integers }k.
```

A finite recurrence sharpens the coefficient to $8.21721907\ldots$. Without Appendix P the elementary and recurrence bounds are $7.37608900\ldots$ and $7.53522311\ldots$ respectively. None gives an explicit starting grid.

**Verification.** Partial Lean. Lean proves the [integer path argument](../SquarePacking/Deficiency/Coefficients/Paths.lean#L61) and the [four-wall estimate](../SquarePacking/Deficiency/Coefficients/Budget.lean#L53). An [exact computation](../verification/external/coefficients/README.md#lower-bound) checks the recurrence. The geometric comparisons, Appendix P and the reduction to integer paths remain manuscript arguments.

[Manuscript](../papers/separating-the-two-directions-in-square-packing.pdf) · [LaTeX](../papers/separating-the-two-directions-in-square-packing.tex)

#### Middle-angle extension

An addendum proposes doubling the charge for intermediate tilts. **The additional geometric argument is under review.** If it holds, then

```math
\liminf_{k\to\infty}a_k\ge
\left(\frac{439804651110400000}{2644666443}\right)^{1/8}
=10.65641472\ldots
```

This would force side $k$ even after $\lfloor10k^{3/8}\rfloor$ deletions for all sufficiently large $k$. The [sharp lower bound](#the-limiting-grid-deficiency) already implies this conclusion independently of the proposed extension.

The issue is whether a tile edge can pay for two different changes of tilt. The argument assigns each split to one endpoint of the full edge between its neighbors. Where a full edge itself carries the increased charge, alignment of the rows must rule out those endpoint charges.

**Verification.** Partial Lean. The [finite accounting](../SquarePacking/Deficiency/Coefficients/Charging.lean#L49) and [numerical deduction](../SquarePacking/Deficiency/Coefficients/Middle.lean#L54) assume the [geometric assignment and phase estimates](../verification/external/coefficients/README.md#middle-angles).

[Addendum](../papers/middle-angles-in-square-packing.pdf) · [LaTeX](../papers/middle-angles-in-square-packing.tex)

## Open questions

- [Can 247 squares fit below side 16?](#fixed-deletion-thresholds) This decides whether $K(9)=17$ given the cited range.
- At the [critical coefficient](#the-limiting-grid-deficiency), does deleting $\lfloor C_\ast k^{3/8}\rfloor$ tiles eventually allow strict compression?
- Can we give effective starting sides for the asymptotic statements with coefficients $21$ and $22$?
- Do the [individual gaps](#gaps-between-starting-sides) satisfy $\Delta_d/d^{5/3}\to3/4096$?
- What geometric constraints does near equality in the [four-wall inequality](#the-limiting-grid-deficiency) impose on a packing?
- Is $c^\ast(k)$ nondecreasing, as [Friedman conjectured](https://erich-friedman.github.io/papers/squares/squares.html)?
- Is $c^\ast(k+1)\le c^\ast(k)+1$ for every $k\ge2$? The step from one to two increases the threshold by two.

## Verification

| Result | Proof and inputs |
| --- | --- |
| [Values by grid size](#values-and-bounds-by-grid-size) and [fixed deletions](#fixed-deletion-thresholds) | [Packing checks and table arithmetic](verification.md#grid-deficiency-tables) · [Reported inputs](#reported-equalities) · [Bounds for all larger sides](#guarantees-for-larger-grids) |
| [Last failure and inverse](#the-last-failure) | **Lean** · [Definition and proofs](../SquarePacking/Deficiency/Thresholds/Basic.lean) · [No three equal thresholds](../SquarePacking/Deficiency/Thresholds/Propagation.lean#L33) |
| [Explicit starting sides](#explicit-bounds-on-the-starting-side) | **Lean** for the [quadratic](../SquarePacking/Deficiency/Thresholds/Explicit.lean#L27) and [three-orientation](../SquarePacking/Deficiency/Thresholds/Three.lean#L17) bounds · **Cited** lower estimate and **partial Lean** upper estimate · [Inputs and rounding](verification.md#fixed-deletion-thresholds) |
| [Growth order and equivalence of limits](#growth-and-limits-of-the-starting-side) | **Lean** · [Order](../SquarePacking/Deficiency/Thresholds/Growth.lean#L127) · [Endpoints](../SquarePacking/Deficiency/Thresholds/Endpoints.lean) · [Equivalence](../SquarePacking/Deficiency/Thresholds/Limits.lean#L51) |
| [General gap estimates](#gaps-between-starting-sides) | **Lean** · [Additive gaps](../SquarePacking/Deficiency/Thresholds/Gaps.lean#L70) · [Relative jumps](../SquarePacking/Deficiency/Thresholds/Jumps.lean#L53) · [Abstract example](../SquarePacking/Deficiency/Thresholds/Example.lean) · [Numerical consequences and assumptions](verification.md#fixed-deletion-thresholds) |
| [Combining last failures](#combining-last-failures) | **Lean + computation** · [Superadditivity](../SquarePacking/Deficiency/Thresholds/Propagation.lean#L58) · [Finite consequences and inputs for sharpness](verification.md#fixed-deletion-thresholds) |
| [Thresholds](../SquarePacking/Deficiency/Basic.lean#L152) and waste | **Lean** · [Left limit](../SquarePacking/Deficiency.lean#L32) |
| Growth order | **Lean** · [Two-sided theorem](../SquarePacking/Deficiency/Asymptotics.lean#L33) · [Height estimate](../SquarePacking/Deficiency/CompressionNecessity.lean#L138) · [Exponent](../SquarePacking/Deficiency/Compression.lean#L99) · [Matching bounds for packings](../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78) |
| [Rectangle deficiency](#rectangle-deficiency) | **Lean** · [Geometric threshold](../SquarePacking/Deficiency/Rectangle/Basic.lean#L105) · [Equivalence with Daniel’s definition](../SquarePacking/Deficiency/Rectangle/Daniel.lean#L14) · [Uniform order](../SquarePacking/Deficiency/Rectangle.lean#L64) · [Fixed height](../SquarePacking/Deficiency/Rectangle.lean#L117) |
| [Sharp rectangle coefficient](#shortening-the-width) | **Lean** · [Lower bound for every width](../SquarePacking/Deficiency/Rectangle/Directional.lean#L22) and [both rectangle counts](../SquarePacking/Deficiency/Rectangle/Directional.lean#L43) · **Lean + cited estimates** · [Uniform limits and comparison with the diagonal](verification.md#sharp-rectangle-deficiency) |
| [One-band upper bound](#one-band-for-an-upper-bound) | **Lean + cited estimates** · [Band input](verification.md#the-right-band-estimate) · [Rounded width](../SquarePacking/Deficiency/Rectangle/Scales.lean#L142) · [Two ends](../SquarePacking/Deficiency/Rectangle/Optimization.lean#L139) · [Uniform bound](../SquarePacking/Deficiency/Rectangle/Upper.lean#L45) |
| [One-sided square deficiency](#shrinking-one-side-of-a-square) | **Lean** · [Two walls](../SquarePacking/Deficiency/Rectangle/TwoWalls.lean#L38) · [Lower bounds](../SquarePacking/Deficiency/Rectangle/Lower.lean#L44) · **Lean + cited estimates** · [Limits, ratios and the longer side](verification.md#one-sided-square-deficiency) |
| Explicit bound | **Partial Lean** · [Perimeter test](../SquarePacking/Deficiency/Effective/Levels.lean#L148) · [Paper, computation and cited input](verification.md#effective-deficiency) |
| Increments | **Lean + computation** · [Envelope](../SquarePacking/Deficiency/Steps/Envelope.lean#L59) · [Geometric checks and packing certificates](verification.md#twelve-steps) |
| Limit points | **Lean** · [Closed interval of limit points](../SquarePacking/Deficiency/Asymptotics.lean#L58) · [Upward crossings](#limit-points) |
| [Sharp lower bound](#the-limiting-grid-deficiency) | **Lean** · [Grid liminf](../SquarePacking/Deficiency/WallSequence.lean#L66) · [Threshold limsup](../SquarePacking/Deficiency/SharpLimit/Bounds.lean#L38) · [Failure at coefficient 21](../SquarePacking/Deficiency/SharpLimit.lean#L67) |
| [Exact coefficient and threshold limits](#the-limiting-grid-deficiency) | **Lean + cited theorem** · [Hosono’s upper bound](verification.md#the-limiting-grid-deficiency) · [Limits, ratio, mean gap and success at coefficient 22](../SquarePacking/Deficiency/SharpLimit.lean) |
| Earlier arguments and error term | **Partial Lean** · [Lower bound](#lower-coefficient) · [Conditional improvement](#middle-angle-extension) · [Proposed error term](#upper-coefficient) · [Checks and remaining arguments](verification.md#deficiency-coefficients) |

[Proof coverage](verification.md#proof-coverage) · [Building the Lean proofs](verification.md#lean-proofs) · [Lean library](lean.md)
