# The centered Hardy–Littlewood maximal inequality for squares

[Results](../../README.md#results) · [Paper](../../papers/two-columns-for-the-centered-square-maximal-inequality.pdf) · [LaTeX](../../papers/two-columns-for-the-centered-square-maximal-inequality.tex) · [Lean theorem](../../SquarePacking/HardyLittlewood.lean#L41) · [Problem 47](https://teorth.github.io/optimizationproblems/constants/47a.html)

**How much of the plane can have a large centered square average for a given total mass?** For the optimal weak type $(1,1)$ constant in the plane, two alternating columns give

```math
c_2\ge \frac{227122773650525}{127238609992919}>1.78501457.
```

**Lean + computation.** Lean proves the bound from a finite integer [certificate condition](../../SquarePacking/HardyLittlewood.lean#L34). Two C++ programs establish that condition from the same [rectangle data](background.txt). Both implementations were developed within this project.

## The construction

Write $Q(x,r)=x+[-r,r]^2$. The squares are axis-parallel and centered at $x$. For an integrable function $f$ on the plane set

```math
Mf(x)=\sup_{r>0}\frac{1}{4r^2}\int_{Q(x,r)}\lvert f(y)\rvert\,dy.
```

Then $c_2$ is the least constant for which $\lambda\lvert\lbrace x:Mf(x)\ge\lambda\rbrace\rvert\le c_2\lVert f\rVert_1$ for every $\lambda>0$. Lean uses a strict superlevel set. The resulting lower bound also applies to the larger non-strict set.

As in [covering measures](../../docs/covering-measures.md), the construction assigns mass to points and regions. Here the radius can depend on the center. Heavy and light columns alternate at spacing one, with row spacing $1.5268636$. Some centers collect enough mass from one atom. Others use several atoms and part of the background. Inside the background, a smaller copy of a successful example supplies the next generation of centers.

| Quantity | Exact value in certificate units |
| --- | ---: |
| Period width and height | $100000000$ and $76343180$ |
| Atom at $(0,0)$ | $3986330677681563$ |
| Atom at $(50000000,0)$ | $2442311695487237$ |
| Area $A$ | $7634318000000000$ |
| Total mass $P$ | $7634316599575140$ |
| Threshold $T$ | $178501425/100000000$ |

The ratio is $TA/P$. The [density correction](../../SquarePacking/HardyLittlewood/Normalization.lean#L83) follows by refining the integer grid and applying [Lin's periodic theorem](../../vendor/lin/CenteredMaximal/Recursive/Periodic.lean#L65). Each atom occupies one fine cell. Adding one step to the witness radius keeps boundary atoms in the square. The loss tends to zero as the grid is refined.

## What the computer checks

A rectangle of centers $J=[l,u]\times[b,v]$ has a common intersection $I=[u-r,l+r]\times[v-r,b+r]$ at radius $r$. If the atoms in $I$ and the base background area inside $I$ have combined mass at least $4Tr^2$, every center in $J$ succeeds.

Each program checks that the 270,922 base rectangles in a quarter period have integer coordinates and disjoint interiors. Reflection in each axis preserves the atoms. The programs subdivide the quarter and put unresolved rectangles into the background, charging only the area outside the base. Dropping a possible witness test cannot certify a rectangle. There is no inference from sampled centers.

| Quarter-period subdivision | Count or area |
| --- | ---: |
| Leaves with a common witness | 25,613,625 |
| Leaves already in the base | 4,213,871 |
| Leaves added to the background | 41,285,087 |
| Total leaves | 71,112,583 |
| Base area | 301,417,204,603,045 |
| Added area | 1,351,998,540 |

To read this as the Lean input, take the union of the base and added rectangles. Include each of its half-open unit cells once with weight one. Their total count over the full period is four times the sum of the last two areas. A leaf in the background is paid. Every other leaf supplies the rectangle and radius in [Period.Covered](../../SquarePacking/HardyLittlewood/Refinement.lean#L45). Background uses half-open cells and the atom count includes both endpoints. Lean proves the [passage to fine cells](../../SquarePacking/HardyLittlewood/Refinement.lean#L158), the recursive estimate and the numerical conclusion.

## Reproduce the bound

From the repository root, use Bash, Python 3, `shasum` and a C++17 compiler supporting signed 128-bit integers.

```sh
bash byproducts/hardy-littlewood/verify.sh
```

[check.cpp](check.cpp) evaluates area using signed rectangle corners. [replay.cpp](replay.cpp) integrates horizontal strips and counts the atoms in the common rectangle by integer division. The [driver](verify.sh) checks the data digest, compares all six witness counts and both areas, and verifies the exact ratio and finite fifteen-stage estimate using rational arithmetic.

Build just the relevant Lean proof and compare its parameters with the checked [inputs](inputs.txt).

```sh
lake build SquarePacking.HardyLittlewood
lake env lean --run byproducts/hardy-littlewood/Export.lean | diff -u byproducts/hardy-littlewood/inputs.txt -
```

The numerical [search](generate.cpp) is optional. It adjusts the background to cover the lowest averages on a mesh. Its floating-point output can depend on the platform. The proof uses the supplied integer rectangles and never calls the search.

## Sources and credits

The construction combines [Yongxi Lin's weighted lattice and recursive argument](https://github.com/CoolRmal/centered-maximal-constant) with [Zi-Ning Ye's adaptive background and density accounting](https://doi.org/10.5281/zenodo.25750179). The [vendored Lean files](../../vendor/lin/README.md) retain Lin's license and notices. The work here refines the spacing, masses and boundary subdivision and derives the normalized bound by integer refinement. OpenAI Codex assisted with the construction, proof, implementation and exposition.
