# Nine deletions at sides 17 through 26

[Geometric proof and rounding bounds](PROOF.md) · [Opposite-wall chains](CHAINS.md) · [Replay driver](verify.py) · [Local coverage verifier](verify.cpp)

For each integer $17\le k\le26$, the grid with nine cells removed gives $s(k^2-9)\le k$. A packing in any smaller square would give disjoint closed tilted tiles inside the open square of side $k$. Each tile claims at least $\theta$ from a measure of mass $M$, and disjoint tiles cannot claim the same selector. The strict test $M<(k^2-9)\theta$ proves the reverse inequality.

| Side $k$ | Count $k^2-9$ | $M/\theta$ (rounded) | Final boxes | Replay group |
| ---: | ---: | ---: | ---: | --- |
| 17 | 280 | 279.977680 | 78,965,001 | `17` |
| 18 | 315 | 314.962710 | 40,581,240 | `18` |
| 19 | 352 | 351.998142 | 34,309,801 | `19` |
| 20 | 391 | 390.959298 | 27,983,241 | `20` |
| 21 | 432 | 431.814603 | 32,385,313 | `21-23` |
| 22 | 475 | 474.989767 | 12,494,000 | `21-23` |
| 23 | 520 | 519.935674 | 17,163,184 | `21-23` |
| 24 | 567 | 566.694326 | Transfer from 25 | `24-26` |
| 25 | 616 | 615.789323 | 61,356,803 | `24-26` |
| 26 | 667 | 666.920685 | Transfer from 25 | `24-26` |

The [corner argument](PROOF.md#8-reusing-a-corner) reuses a square of side $9.5$ in the steps from 21 to 22 and from 22 to 23. The [two symmetry transfers](PROOF.md#9-two-transfers-from-side-25) build new measures on sides 24 and 26 using the same side-25 calculation. Each of the ten sides has its own exact mass comparison.

The [written chain argument](CHAINS.md) uses the point clearance in these checks to show that a packing of $k^2-9$ tiles on the closed board contains a chain of $k$ upright tiles joining opposite walls. It applies at all ten sides.

## Replay

From the repository root, run the driver with Python 3.10 or later and a recent GCC or Clang supporting C++17, GNU vector types, arithmetic signed right shifts and signed 128-bit integers.

```sh
python3 -IBu verification/external/nine-deletions/verify.py
```

The default runs all six groups. To check just one group, use the last column of the table. For example, this checks all three sides from 24 through 26 using four threads.

```sh
python3 -IBu verification/external/nine-deletions/verify.py --group 24-26 --jobs 4
```

The full replay is CPU intensive. The driver compiles once in a temporary directory and defaults to at most eight threads. Use `--cxx` or `CXX` to select the compiler. The only Python dependencies are in the standard library. The replay works offline.

For a quick check of input hashes, table formats, line masses, thresholds and shared corner rows, use `--inputs-only`. This skips geometric coverage, point accounting and the final mass comparisons.

## What the driver checks

The [manifest](SHA256SUMS) gives the SHA-256 digests of the uncompressed files in [data](data). Each direct side has a line table (`.dat`) and two trees of subdivisions (`.large` and `.small`). Sides 17–19, 23 and 25 also have prescribed point weights (`.points`). The trees store only splitting decisions.

The C++ verifier regenerates the initial regions, visits both children of each split and bounds the line contribution on every terminal box. Sides 17 and 18 can require further bisections. The driver reads fresh output from a successful process, checks every point requirement, constructs the inherited and transferred measures, and compares integer costs. A successful run prints a strict inequality and a `PASS` line for every side in the selected group. The decimal ratios are for readability.

## What Lean proves

[Directional counting](../../../SquarePacking/Finite/Directional.lean#L60) bounds the total claim on a row by its weight. [Point masses](../../../SquarePacking/Finite/NineDeletions/Selectors.lean#L44) are constant rows. Lean proves the [corner extension](../../../SquarePacking/Finite/NineDeletions/Transfer.lean#L71), the [transfer from side 25](../../../SquarePacking/Finite/NineDeletions/Transfer.lean#L60) and [all ten strict mass inequalities](../../../SquarePacking/Finite/NineDeletions.lean#L43).

The [replay hypotheses](../../../SquarePacking/Finite/NineDeletions.lean#L49) specify the inputs supplied by the programs. They are the total row weights, coverage on six full boards, coverage outside the inherited corners at 22 and 23, and the finite comparisons of reflected rows. The [proof](PROOF.md) explains the subdivision estimates, rounding and row encoding. These checks run outside Lean.

The [budget file](inputs.txt) lists $k$, the line numerator $A$, the point numerator $B$ and the threshold numerator $E\theta$ in that order. Each replay checks its exact values against the file. CI compares all ten rows with the [Lean export](Export.lean).

```sh
dir=verification/external/nine-deletions
lake build SquarePacking.Finite.NineDeletions
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
```

The [finite deduction](../../../SquarePacking/Finite/NineDeletions.lean#L72) uses only the replay hypotheses. The [interval theorem](../../../SquarePacking/Finite/NineDeletions.lean#L91) also takes the [cited result from side 27](https://github.com/jlevy/squares/issues/1512).

## Attribution

The selector construction and C++ code adapt Joost de Winter’s [side-13 verifier](https://github.com/JoostdeWinter/square-packing/blob/88ddc204d139548c90fc456b554d6affcb77dbc6/s161_proof/verify.cpp) and [side-8 argument](https://github.com/JoostdeWinter/square-packing/blob/88ddc204d139548c90fc456b554d6affcb77dbc6/s58_proof/PROOF.md). The initial table for side 20 came from his [217-square calculation](https://github.com/JoostdeWinter/square-packing/blob/88ddc204d139548c90fc456b554d6affcb77dbc6/s93_s217_proof/data217.txt). The [MIT license](LICENSE) accompanies these adaptations.
