# Weighted planes at sides four through eight

[Minimum side results](../../../results/finite-cube-packing.md#weighted-parallel-planes) · [Lean reduction](../../../SquarePacking/CubePacking/GridCover.lean) · [Verifier](slabs.cpp) · [Expected output](expected.txt)

The Lean theorem `GridPlanes.minimumSide_eq_of_cover` takes a single computational hypothesis at each side $k$,

```math
\texttt{Covered}\;k\;(\texttt{initialBox}\;k).
```

It says that a finite tree of rational subdivisions passes the tests in [GridCover.lean](../../../SquarePacking/CubePacking/GridCover.lean). The C++ program traverses such a tree. It computes both children of every split and checks each leaf as it goes. The tree stays outside Lean. The proof of the resulting packing bounds therefore depends on the implementation of this verifier.

## Reproduce the computation

From the repository root, run the following with Bash and a GCC or Clang C++17 compiler supporting signed `__int128` and the undefined-behaviour sanitizer.

```sh
bash verification/external/weighted-planes/verify.sh
```

Set `CXX` to select the compiler. The [runner](verify.sh) compiles in a temporary directory, reads [inputs.txt](inputs.txt) and compares the complete output with [expected.txt](expected.txt). A failed test, unresolved box, sanitizer error, nonzero exit or output difference fails the run.

| Side | Integer budget numerator | Terminal boxes | Paid by area | Maximum depth |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 579392 | 846,033 | 841,086 | 42 |
| 5 | 1178950 | 950,007 | 937,668 | 43 |
| 6 | 2089152 | 426,519 | 421,871 | 43 |
| 7 | 3349052 | 1,095,400 | 1,076,998 | 44 |
| 8 | 5039104 | 1,102,196 | 1,090,062 | 45 |

Each budget has denominator 10,000. The other terminal boxes are excluded by the order, unit norm or wall constraints. The counts help detect changes to the search. The justification comes from the individual tests and complete traversal.

## Compare the input with Lean

[Export.lean](Export.lean) reads the actual [weights and first counts](../../../SquarePacking/CubePacking/GridCover/Planes.lean) and [initial boxes](../../../SquarePacking/CubePacking/GridCover.lean). All six endpoints must be exactly representable at scale $S=10^8$. After building the module, run

```sh
set -o pipefail
dir=verification/external/weighted-planes
lake build SquarePacking.CubePacking.GridCover
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
```

For each side the header is `k firstCount bLo bHi cLo cHi hLo hHi planeCount`. The next `planeCount` rows give $p$ and $w_p$, with height $p/100$ and physical weight $w_p/10000$. Omitted weights are zero. Lean adds reflected weights before export, including both contributions at the middle plane. For instance the middle weight numerator at side four is $6256$.

The CI jobs check the input comparison and external traversal separately. The standalone command can run without a Lean installation. It assumes the supplied input file is the correct export.

## Why the traversal supplies the hypothesis

Write $a\ge b\ge c\ge0$ for absolute vertical edge components, $a^2+b^2+c^2=1$, and $h$ for the bottom height. Lean handles $b\le1/1000$ [directly](../../../SquarePacking/CubePacking/GridCover/Phases.lean#L213) and reduces the other orientations to $2h+a+b+c\le k$ by reflection. The extra phase statistic in the C++ output is a cross-check of the original computation. It plays no role in the cover proof.

1. **Root and splits.** Lean proves that the remaining triples lie in $[1/1000,71/100]\times[0,58/100]\times[0,(k-1)/2]$. The verifier bisects a longest edge in the original box. The split coordinate is a rational multiple of $1/S$ and belongs to both children. The three split constructors in `Covered` express exactly these closed subdivisions.
2. **Tightening.** Denote the tightened box by $[b,u]\times[c,v]\times[h,w]$, using $b,c,h$ here for lower endpoints. Replace the lower $b$ endpoint by its maximum with $c$, and $v$ by its minimum with $u$. Ordering forces both changes. An empty interval or $2b^2+c^2>1$ gives `Box.excluded`.
3. **Largest component.** The program computes lower and upper bounds $a_-,a_+$ by integer square roots. It explicitly tests $a_-\le b$ or $a_-^2+u^2+v^2\le1$, and $a_+^2+b^2+c^2\ge1$. These are the witness inequalities in `Box.accepts`. A leaf closes immediately if $a_->a_+$ or $2h+a_-+b+c>k$.
4. **Area.** Otherwise, for each plane at height $z$ the verifier lower-bounds the [rational band term](../../../SquarePacking/CubePacking/GridCover/WeightedSections.lean) below. It closes the leaf only if the weighted sum of lower bounds reaches $10000a_+$. If it cannot close or split a box, it stops with an error.

```math
\max\lbrace0,\;F_{u,v}(z-w)-F_{b,c}(z-h-a_-)\rbrace.
```

Here $F_{b,c}(d)$ is the area of $bX+cY<d$ in the unit square. For $b\ge c>0$ and $0<d<b+c$, expanding [Lean’s two finite differences](../../../SquarePacking/CubePacking/Sections/UniformCaps.lean) gives

```math
F_{b,c}(d)=\frac{d^2-(d-b)_+^2-(d-c)_+^2}{2bc}.
```

The function is zero for $d\le0$ and one for $d\ge b+c$ when $b>0$. At $c=0$ the interior formula is $d/b$. With both widths zero the strict cut is the indicator of $d>0$.

**Rounding.** In `slabs.cpp` all lengths are stored as integers scaled by $S$. The function `capFloor` returns $\lfloor S F\rfloor$. The first cap is rounded down. The subtracted cap is bounded above by zero for a nonpositive cut, and by $\min(S,\lfloor SF\rfloor+1)$ otherwise. Thus the integer `mass` divided by $S$ is at most the exact rational sum in `Box.accepts`. Comparing `mass` with $10000$ times the scaled upper witness is sufficient, even at an exact integer division.

**Arithmetic bounds.** The parser enforces widths in $[0,S]$, heights at most $8S$ and at most 801 positive weights, each at most 10,000. In the quadratic branch $d<2S$, so each square is below $4S^2$ and the denominator is at most $2S^2$. These fit in signed 64 bits. The product of the numerator by $S$ uses signed 128 bits. The weighted sum is at most $801\cdot10000\cdot S$. The runner also checks for undefined behaviour during the traversal.

**Conclusion.** Lean proves [soundness of every accepted leaf and split](../../../SquarePacking/CubePacking/GridCover.lean#L109) and the [minimum side and deletion consequences](../../../SquarePacking/CubePacking/GridCover.lean#L153). Neither the output log nor the external program is imported as a Lean axiom.
