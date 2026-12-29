# Exact examples for orientations and tilt

[Results and proof status](../../../docs/orientations.md#verification) · [All checks](../../../docs/verification.md#orientations-and-tilt)

Run from the repository root with Python 3.10 or later. The scripts use the standard library and stop on the first failure.

```sh
python3 -IBu verification/external/orientations/block.py
python3 -IBu verification/external/orientations/signed_margin.py
python3 -IBu verification/external/orientations/compression_angles.py
python3 -IBu verification/external/orientations/three_tilt.py
python3 -IBu verification/external/orientations/fixed_tilt.py --test
python3 -IBu verification/external/orientations/four-angle/verify.py
```

The scripts test selected examples from the papers. Lean proves the [general staircase construction](../../../SquarePacking/WastedSpace/Orientations.lean) and [explicit signed bounds](../../../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean) independently of the examples. The compression script covers finite instances of the new constructions.

The [four-orientation certificate](four-angle/README.md) verifies a complete packing of 2,473,902,629,914 squares at side 1,572,864.5. It checks both end walls tile by tile and counts the grid and parallel stacks algebraically.

## Comparing the three constructions

[The comparison](../../../docs/assets/orientation-comparison.svg) uses the first [two-orientation layout](../goebel/half-unit/README.md#constructing-the-bases), the [staircase block](#staircase-blocks) at $q=8$ and offset $1/2$, and the [top band](four-angle/README.md#reconstructing-the-board) at its left end. Each window covers $0\le x\le10$. The height intervals are $[0,12]$, $[30,42]$ and $[260,272]$ in the three local coordinate systems. The first window is reflected vertically so all three stacks have negative tilt. Colors distinguish orientations within each window. Angles in the caption are rounded to the nearest hundredth of a degree.

Run `python3 -IB verification/external/orientations/figure.py --check` to compare the drawing with the source layouts. Omit `--check` to redraw it. The geometric checks use the original coordinates before rounding or clipping.

## One common tilt

The [common-tilt theorem](../../../docs/adding-squares.md#one-tilt-for-all-large-grids) uses one angle for every grid from a specified size onward.

[fixed_tilt.py](fixed_tilt.py) evaluates [Theorem 2](../../../papers/extra-squares-and-a-fixed-tilt.pdf#page=3) for rational $\alpha,\Delta$. Each tilt coordinate is represented as $x+y\sqrt B$ with rational coefficients. The script checks the unit vector, band dimensions, side offset and count with exact arithmetic. The [Lean proof](../../../SquarePacking/Finite/Goebel/FixedTilt.lean#L37) covers all real parameters in the stated range and every eligible grid size.

```sh
python3 -IBu verification/external/orientations/fixed_tilt.py 1/2 1/10
python3 -IBu verification/external/orientations/fixed_tilt.py 1/2 1/10 --k 14000
```

The first command uses $K=10125$. Both give $q=338$ and $h=14173/40500$. The core side changes from $9788$ to $13663$, while the tilt stays fixed. The `--test` option compares the parameters at $K$ and $K+1009$ for 741 pairs of inputs.

## Staircase blocks

[block.py](block.py) constructs the four tile families of [Three orientations suffice for optimal-order square packing](../../../papers/three-orientations-suffice-for-optimal-order-square-packing.pdf), Section 6. Take $\gamma=2\arctan(1/q)$, so $c=\cos\gamma$, $p=\sin\gamma$ and $t=1-c$ are rational. The width is $W=w_0+\lambda t$.

- For $q=6,7,8,29/3,12,16,20$ the standard offsets are $\lambda=0,1/2,9/10$.
- For $q=8,29/3,12$ put $z=2/t-m/c-8p-2p/c$ and let $e$ be its fractional part. With $\Delta=10^{-10}$, check $e-\Delta,e,e+\Delta,1-\Delta$. At the tie $e$ the integer row count drops by one and the output width must equal $w_0$.

The program checks the row count bounds, the reset interval, the number of tiles, containment against all four walls and disjoint interiors. Coordinates lie in $\mathbb Q(\sqrt{1+t^2})$. After clearing denominators each sign test uses integers, with equality allowed for contact. A floating-point guess for the bin containing a center is corrected by exact comparisons at both endpoints. Bins of side two suffice because two unit squares with intersecting interiors have centers less than $\sqrt2$ apart. Each nearby pair is tested on the edge normals of both squares. The printed waste ratio is diagnostic.

The default run checks **33 blocks, 464,089 tiles and 7,883,371 nearby pairs**. To select rational parameters, pass them as arguments. This runs just the three standard offsets for each value. The middle case for $q=8$ gives the [illustrated block](../../../docs/assets/three-orientation-block.svg).

```sh
python3 -IBu verification/external/orientations/block.py 8 29/3
```

## Signed tile margin

[signed_margin.py](signed_margin.py) checks the strict estimate in Section 7 of [Tilt scales and one extra square](../../../papers/tilt-scales-and-one-extra-square.pdf). It uses the continuous piecewise linear choice of the periodic profile $p$ that is zero through distance $0.12$ from an integer and one from distance $0.20$ onward. Its mean is $17/25$. The script clips each tile against the retained intervals of both coordinates, then integrates the affine weight on each polygon using its area and first moments.

Let $J$ be the raw mass of one full period cell and $H$ the weight normalized by $J$. For slit widths $\varepsilon=1/200,1/1000,1/10000$ the script first checks the mass of a translated upright square. It then tests both signs of $\alpha=2\arctan(1/q)$ for $q=200,331,1000,10000$, eight offsets near a slit and five offsets in the other direction. Rational arithmetic checks

```math
J\int_Q H\;\ge\;J+17\varepsilon(\sec\alpha-1).
```

The default run checks **960 strict margins and three upright normalizations**. The [Lean proof](../../../SquarePacking/WastedSpace/GridThreshold/StrictSign.lean#L41) gives the coefficient $17$ for every eligible placement with $0<\varepsilon\le1/200$ and $0\le\alpha\le1/100$. This strengthens the coefficient $16$ in the paper's direct argument. The script integrates the weight independently of the [section comparison](../../../SquarePacking/WastedSpace/GridThreshold/OverlapSections.lean) in Lean.

## Strict compression

[three_tilt.py](three_tilt.py) checks [the all-grid construction](../../../papers/how-many-orientations-does-strict-compression-need.pdf#page=10) at $k=t^5$ for $t=12,13,16,20,21$. It checks both strip lengths and the extreme positions of every row and column of the common end. The only irrational quantity needed for the counts is the second tangent. Its square is rational, so integer square roots suffice for both side counts, including ties. [Lean proves the general result](../../../SquarePacking/WastedSpace/CompressionAngles/Explicit.lean#L83) independently.

| Grid side $k$ | Deletions in the construction | Uniform upper bound rounded down |
| ---: | ---: | ---: |
| 248,832 | 2,720 | 2,842 |
| 371,293 | 3,152 | 3,277 |
| 1,048,576 | 4,588 | 4,765 |
| 3,200,000 | 6,900 | 7,176 |
| 4,084,101 | 7,588 | 7,854 |

[compression_angles.py](compression_angles.py) checks the two asymptotic constructions in [How many orientations does strict compression need?](../../../papers/how-many-orientations-does-strict-compression-need.pdf). For ten values of $q$ from 16 through 203 and both budgets, it tests the first, last and one seeded interior value of $k$ rounding to that $q$. Each instance uses both band lengths.

- The band dimensions, sampled column vertices and middle-row lengths are rational. The row check uses the same cut for every row and checks the active column count against the adjacent integer base levels.
- In each wall, $p=\tan\alpha$ and $D=\sec\alpha$ are rational. The only new radical is $\sin\beta=\sqrt{1-(1-p)^2}$. The script uses integer square roots after clearing denominators. Contact is allowed.
- As the incoming width varies over its interval, the row count can only be the floor or ceiling of the initial ceiling argument. For both counts the script checks the loss and height at both extreme widths, the reset at a representative width and the separating lines of all four tile families. For each fixed vertex the inequalities are affine in the indices, so it suffices to check the corner indices. The [Lean reset proof](../../../SquarePacking/WastedSpace/CompressionAngles/Alignment.lean#L65) covers all incoming widths satisfying its hypotheses.

The default run covers **60 instances, 21,584 column vertices, 7,500 row tests, 180 walls, 360 block cases and 14,400 wall vertices**. Lean proves the [three-orientation](../../../SquarePacking/WastedSpace/CompressionAngles/Three.lean#L56) and [four-orientation](../../../SquarePacking/WastedSpace/CompressionAngles/Four.lean#L78) bounds independently. The script follows the paper's formulas. The Lean construction for four angles uses a slightly lower column ceiling and a different nominal block width, as described in [Section 9](../../../papers/how-many-orientations-does-strict-compression-need.pdf#page=10).
