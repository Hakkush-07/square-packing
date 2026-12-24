# Twenty squares from 114 cubes

For one arbitrarily oriented unit cube in a slab of height five, let $A_Q(z)$ be the area of its horizontal section at height $z$, and $J_Q(z)$ be one if that closed section contains a full unit square and zero otherwise. The computation establishes

```math
\sum_z \bigl(x_z A_Q(z)+y_z J_Q(z)\bigr)\ge1 .
```

Summing this inequality over a packing at side $L<5$ forces twenty square-containing sections at a common height when there are 114 cubes. Lean and the external checks establish the one-cube estimate together. The catalog identifies the planar assumptions for each further bound. [Paper](../../../papers/twenty-squares-from-114-cubes.pdf) · [Finite cube catalog](../../../results/finite-cube-packing.md#twenty-squares-from-114-cubes)

## Replay

From the repository root, run both implementations with Python 3.9 or later and a C++17 compiler supporting signed 128-bit integers and the undefined-behaviour sanitizer.

```sh
python3 -m pip install z3-solver==4.15.4.0
python3 -IBu verification/external/square-sections/arithmetic.py
sh verification/external/square-sections/verify.sh
```

The script compares each complete output with the same expected file and exits on the first difference. The Python program uses arbitrary-precision integers and the standard library. Set `CXX` to select the compiler. The C++ program reads the same table on standard input. Both traverse 210,793 boxes, exclude 3,106 leaves and certify 102,291. The maximum depth is 56. [Python](verify.py) · [C++](verify.cpp) · [Expected output](expected.txt)

The 74 rows each give a height $i/100$ and two integer weights $p,q$ in units of $1/100000$. Add both weights at $i/100$ and $5-i/100$, including both copies at $i=250$. The area weights sum to $4.10624$ and the square weights sum to $0.596$. Only fourteen distinct heights carry positive square weights. The paper's figure reads this table directly. Its SHA-256 is `e558f9adfc593ff59920444effa4f4f1c30d20978b4bf81b0fe4a8ceca541dec`. [Weight table](weights.txt)

To compare all rows with the Lean input, run the following in Bash from the repository root.

```sh
set -o pipefail
lake build SquarePacking.CubePacking.SquareSections
dir=verification/external/square-sections
lake env lean --run "$dir/Export.lean" | diff -u "$dir/weights.txt" -
```

## Reading the computation

- The three direction cosines satisfy $a\ge b\ge c\ge0$. When $b\le0.001$, 201 phases cover the possible heights of the lowest vertex. The least score is $100014984/100000000$ at phase 169.
- Elsewhere both programs bisect the original box on its longest edge and include its midpoint in both children. Within each box the depth tests credit a square only when one of the two inscribed-square directions works throughout its feasible part. For $a\ge0.9$ the shortcut in the paper covers both directions together.
- For the area estimate, the paper integrates the positive part of an affine function to form $D$. Two affine supports, two subtracted values of $D$, and a separately affine upper bound for $ab$ give a separately concave lower bound. The whole rectangular box lies inside $b^2+c^2<1$, so all eight corners may be evaluated, including infeasible corners. Both programs round the supports down and the subtracted values up after this reduction. Python computes the supports from squared positive parts. C++ integrates their active intervals.
- The C++ checker bounds the input before forming products. At length scale $10^8$, its square-root arguments are at most $10^{16}$ and the coordinates used in $D$ are below $6\cdot10^8$. Its 64-bit squares stay below $4\cdot10^{17}$. Terms involving second moments or cleared denominators use signed 128-bit arithmetic.

## What Lean proves

[Band.lean](../../../SquarePacking/CubePacking/SquareSections/Band.lean) uses the physical projection Jacobian and integrates the clipped fibers to prove the required direction of the four-term area inequality. [Supports.lean](../../../SquarePacking/CubePacking/SquareSections/Supports.lean) integrates the affine function on a fixed subinterval. The result is a global lower support, exact when the subinterval is the active part of the ramp.

[LocalChecks.lean](../../../SquarePacking/CubePacking/SquareSections/LocalChecks.lean) derives `OneCubeBound` from `LocalChecks`. It handles the horizontal case without division by the tilt, integrates the near-axis phase estimate, uses the [eight-corner theorem](../../../SquarePacking/CubePacking/SquareSections/IntegratedArea.lean) elsewhere and applies both [inscribed-square tests](../../../SquarePacking/CubePacking/Sections/SquareDirections.lean). Sorting and reflection preserve the required score, including the doubled midpoint.

[arithmetic.py](arithmetic.py) checks the inequalities over arbitrary reals with Z3. It covers the two endpoint fibers at fixed transverse coordinate, active-interval formulas for the suffix moments, the orientation and product bounds, rounded supports and both depth tests. [verify.py](verify.py) and [verify.cpp](verify.cpp) supply the actual phases and boxes. The Lean kernel checks the deduction from these inputs. [Counting](../../../SquarePacking/CubePacking/SquareSections/Counting.lean) · [Packing conclusions and separate planar assumptions](../../../SquarePacking/CubePacking/SquareSections.lean)

Lean takes the planar equalities as separate hypotheses. [Joost de Winter's $s(20)=5$](https://squaremath.org/cases/20.html) gives exact side five from 114 through 125 cubes and $s_3(113)>4.97607$. [Evan Daniel's $s(21)=5$](https://squaremath.org/cases/21.html) independently gives side five from 115. The two replays here check only the cube certificate. [De Winter's submission and review](https://github.com/jlevy/squares/issues/1227)
