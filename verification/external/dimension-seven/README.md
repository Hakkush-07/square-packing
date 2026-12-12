# Two unit hypercubes in dimension seven

[Result](../../../results/hypercube-packing.md#two-cubes-through-dimension-seven) · [Lean theorems](../../../SquarePacking/HypercubePacking/Seven.lean) · [Leaf inequalities and rounding](arithmetic.md) · [Verification guide](../../../docs/verification.md#dimension-seven)

The computer-assisted result is $s_7(2)=2$. In fact, every closed unit cube in $[0,2]^d$ contains the centre for $1\le d\le7$. The proof allows independent orientations. It extends [H. Hosono’s argument through dimension six](https://github.com/wand125/square-packing/tree/7c3e68ec3fa770afd5f46cc501802ea65af34321/problems/cubes-n-dim/spectral) and runs independently of the earlier certificates. See the [MIT notice](Hosono-MIT-LICENSE).

## Reproduce the checks

From the repository root, run the following in Bash. The two external checks need a C++17 compiler with signed `__int128` and the undefined-behaviour sanitizer. Set `CXX` to select the compiler. The script builds in a temporary directory and compares the inputs and the complete output with [inputs.txt](inputs.txt) and [expected.txt](expected.txt).

```sh
bash verification/external/dimension-seven/verify.sh
```

| Program | Explicit Lean hypothesis | Reproduced calculation |
| --- | --- | --- |
| [allocation.cpp](allocation.cpp) | [Seven.AllocationCover](../../../SquarePacking/HypercubePacking/Seven/AllocationCover.lean#L41) | 32,768 first-coordinate intervals, 4,729,500 terminal second-coordinate intervals |
| [seven.cpp](seven.cpp) | [Seven.SimplexCover](../../../SquarePacking/HypercubePacking/Seven/SimplexCover.lean#L41) | 6 starting simplices, 11,628,302 nodes, maximum depth 38 of 44 |

The simplex search accepts 2,021,210 leaves by the spectral estimate and 3,792,944 by the quadratic estimate. Each leaf needs one estimate that works for **all seven vertices**. A failed comparison at the depth limit stops the run.

To compare the same inputs with the Lean definitions, run

```sh
set -o pipefail
dir=verification/external/dimension-seven
lake build SquarePacking.HypercubePacking.Seven
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
```

[Export.lean](Export.lean) checks the constants and initial vertices. The arithmetic and traversal in the two programs remain external. Lean uses neither the counts nor a program exit status as a proof of a cover.

## From a column to the centre

Write $U$ for the orthogonal matrix of a tile. Reflect rows so that the column under consideration is a nonnegative vector $x$, and write $Y$ for the remaining columns. Put $w_i=\sum_j |U_{ij}|$, $S=\sum_i x_i$ and $L=\sum_{i,j}x_i|Y_{ij}|$. The walls of the box bound the displacement along the chosen intrinsic axis by half of

```math
F=\sum_i x_i(2-w_i)=2S-1-L.
```

Thus $F\le1$ for each column puts the box centre in the tile. The [centre criterion](../../../SquarePacking/HypercubePacking/CenterCriterion.lean) also underlies the common-ball theorem. Here the [one-point piercing bound](../../../SquarePacking/HypercubePacking/Seven/Center.lean) then excludes two tiles at every strictly smaller side. The grid gives the matching upper bound.

If some $x_i^2>5/6$, an [orthogonal correction](../../../SquarePacking/HypercubePacking/Seven/Polar.lean) reduces the dimension while preserving the necessary row bounds $w_i\le2$. [Induction](../../../SquarePacking/HypercubePacking/Seven/Induction.lean) handles this case. Otherwise adding identity rows and columns brings the dimension to seven and preserves $F$. Sorting gives $p_i=x_i^2$ in decreasing order, with $\sum_i p_i=1$ and $p_0\le5/6$.

## Why two estimates suffice

Both estimates aim to show $L\ge2(S-1)$. The [column proof](../../../SquarePacking/HypercubePacking/Seven/Columns.lean) uses whichever estimate succeeds on a given simplex.

- **Spectral estimate.** Each remaining column $y$ yields a zero-sum vector $z_i=x_i y_i$. [Pairing](../../../SquarePacking/HypercubePacking/Seven/Spectral/Pairing.lean) bounds the sum of the Euclidean norms of these vectors by pairing each with an explicit unit vector. In each nonzero column mark the largest positive and largest negative entries in magnitude as one pair. The [opposite-sign estimate](../../../SquarePacking/HypercubePacking/Seven/Spectral/Correction.lean) and the [row identities](../../../SquarePacking/HypercubePacking/Seven/Spectral.lean) give an additional lower bound from the pairs left unmarked. At least fifteen of the 21 pairs remain.
- **Quadratic estimate.** The weighted masses on the two signs of $y$ agree. When this mass is positive, each group has at most six entries. The [allocation inequality](../../../SquarePacking/HypercubePacking/Seven/Quadratic/Allocation.lean) bounds the loss from splitting each pair between its two entries. Applying the [error bound](../../../SquarePacking/HypercubePacking/Seven/Quadratic/Defect.lean) to the [two groups](../../../SquarePacking/HypercubePacking/Seven/Quadratic/Groups.lean) gives a factor of $1.011$. The [quadratic proof](../../../SquarePacking/HypercubePacking/Seven/Quadratic.lean) treats zero mass directly and sums over the remaining columns.

[Values.lean](../../../SquarePacking/HypercubePacking/Seven/Simplex/Values.lean) relates these two estimates to the vertex expressions $Q$ and $G$. Lean proves [coverage by the six initial simplices and both children of every split](../../../SquarePacking/HypercubePacking/Seven/Simplex/Domain.lean), the [interpolation errors](../../../SquarePacking/HypercubePacking/Seven/Simplex/Interpolation.lean) and the [implication from the leaf tests to the full domain](../../../SquarePacking/HypercubePacking/Seven/SimplexCover.lean). The [arithmetic guide](arithmetic.md) gives the comparisons made by the external programs.
