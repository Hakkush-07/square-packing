# Computational checks for seventeen cubes

[17-cube proof](proof.md) · [Verification guide](../../../docs/verification.md) · [CI workflow](../../../.github/workflows/verify.yml)

The proof that $s_3(17)=3$ uses four groups of geometric tests. The programs check finite families of inequalities. Each guide explains the reduction to the program and any cases treated analytically. The [Lean reduction](../../../SquarePacking/CubePacking/Seventeen.lean#L52) names the local statements required for the conclusion.

## Reproduce the computations

From the repository root run the following command. The full run takes several minutes. It needs Bash, Python 3.9+ with the standard library, and a C++17 compiler supporting signed `__int128`, the GCC bit-count builtins and the undefined-behaviour sanitizer. The motion and cross groups need only Bash and C++ plus the usual Unix utilities. Set `CXX` to select the compiler.

```sh
bash verification/external/side-three/verify.sh
```

The [runner](verify.sh) also accepts `motion`, `cross`, `assignment` or `propagation` individually. It compiles into a temporary directory and compares the complete output of each group with the recorded traversal. Compilation errors, unresolved boxes, sanitizer failures and differences in output fail the run. No network connection, Lean installation or manuscript files are needed for this step.

## Which calculation supports which statement?

| Group and explanation | Geometric input | Expected output |
| --- | --- | --- |
| [Motion](motion.md) | [Two paths](../../../SquarePacking/CubePacking/SideThree/LocalFrame.lean#L139). At each time at least one moving point belongs to the cube. | [2,841,690 nodes](motion/expected.txt) |
| [Cross-edge](cross.md) | [One extra point](../../../SquarePacking/CubePacking/Seventeen/Cross.lean#L44). Avoiding an extended patch forces a hit one fiftieth beyond the corner. | [4,531,612 nodes](cross/expected.txt) |
| [Assignment](assignment.md) | [RoleGeometry.assign](../../../SquarePacking/CubePacking/Seventeen/Roles.lean#L17). Supply a corner or incident face for an edge tile with a shifted mark. | [Six programs](assignment/expected.txt), including 57,739,254 assignments in the mixed case |
| [Propagation](propagation.md) | [Propagation](../../../SquarePacking/CubePacking/Seventeen/Relay.lean#L60). Four implications named `four`, `near`, `far` and `eff`. | [Five programs](propagation/expected.txt), including all three relay passes |

Lean proves the changes of coordinates for [motion](../../../SquarePacking/CubePacking/SideThree/LocalFrame.lean#L144) and [cross-edge](../../../SquarePacking/CubePacking/Seventeen/Cross.lean#L50). In the resulting local frame the opposite square lies at height $-0.5$. The cross-edge test adds the convex hull with one more point. Both C++ programs handle the range where the second-largest absolute vertical component is at least $0.05$. The two guides also give the separate analytic arguments through $0.05$.

Check the Lean reduction for the four groups with

```sh
lake build SquarePacking.CubePacking.Seventeen
```

## Continuous reductions

The [public theorem](../../../SquarePacking/CubePacking/Seventeen.lean) `minimumSide_seventeen_of_checks` uses the five finite subdivisions and oblique certificate, two domains of `PathChecks`, `AssignmentChecks` and `Propagation`. The smaller cross-edge hull supplies both side-three proofs. To replay that version, include the strengthened cross-edge calculation in the sixteen-cube suite.

```sh
python3 -m pip install z3-solver==4.15.4.0
dir=verification/external/side-three
python3 -IBu "$dir/near.py"
python3 -IBu "$dir/tilted.py"
python3 -IBu "$dir/centres.py"
python3 -IBu "$dir/corners.py"
python3 -IBu "$dir/incidence.py"
bash verification/external/sixteen/verify.sh forced-points
```

The [arithmetic driver](../six-deletions/rules.py) checks a nonempty domain for each implication, then requires unsatisfiability of the counterexample over the reals. A timeout, an unknown answer or a counterexample fails the run. These are separate implications. The correspondence between the formulas, the program branches and the Lean inputs is part of the external proof.

| Domain | Checks and deductions |
| --- | --- |
| Near-horizontal motion and cross | [Near](near.py) checks the signed wall losses, possible bottom violations, moving-point inequalities and extra point $(.505,.02,-.5)$. The two smaller absolute vertical entries are at most $.05$. |
| Remaining motion and cross | [Frames](frames.py) and [tilted inequalities](tilted.py) check angle ranges, offsets, vertical cutoffs, height elimination, minors and projected cuts. [Lean](../../../SquarePacking/CubePacking/Seventeen/Paths.lean) turns bottom witnesses into contradictions, proves the $.524$ extension lies in the $.528$ hull, and derives both normalized statements. |
| Assignments | [Centres](centres.py) checks the ordered cases, small-centre and mixed estimates. [Corner tests](corners.py) include the small parameter ranges skipped by transverse and junction, the sign cases and the linear bound near the origin. [Lean](../../../SquarePacking/CubePacking/Seventeen/Vertices.lean) fills the rectangles by convex interpolation and extracts the two fifths. |
| Propagation | [Centres](centres.py) includes the negative second-coordinate case, two-disk and height restrictions and stronger chord shortcut. [Incidence](incidence.py) checks 2,304 signed views and the 63 assignment and seven propagation arrays by compiling each setup with a point dump in place of the search. It checks patch, wing, segment and triangular hull membership in thousandths. |

The C++ searches run independently of these checks. The proof for 17 uses no conclusion about the existence of a common-face owner for 16.

## Reading the code

- The [vertical frame code](common/vertical.hpp) uses scale $10^8$ and a common sign enumeration and height elimination. The motion test also intersects rational intervals for time using exact cross products.
- The [point assignment search](common/search.hpp) uses [intervals at scale $10^7$](common/interval.hpp). The five callers specify required and forbidden points in thousandths. The shared search tries possible violated faces, updates intrinsic coordinate bounds and subdivides the orientation if any assignment survives. The junction test uses the same interval arithmetic.
- [Transverse and shield estimates](common/dyadic.hpp) use scale $2^{26}$. The [additional chord check](propagation/check.cpp) uses scale $10^8$ and a different ordering of the axes.
- [Small-centre boxes](common/centres.py) use Python integers at scale $10^5$. Both halves of each split include the dividing plane.

All scales are fixed within each program. For C++ multiplication the minimum and maximum of the four endpoint products enclose the product interval. The programs round the lower endpoint down and the upper endpoint up, sometimes allowing one additional grid unit. For a signed numerator, subtracting or adding the scale minus one before C++ division toward zero is conservative even when it widens the interval. Trigonometric bounds use rational half-angle formulas. The runner enables fatal checks for undefined behaviour, including signed overflow, throughout each C++ traversal.

The point tables and reference counts come from the original computations for the seventeen- and eighteen-cube arguments. The [finite covers](../side-three-covers/README.md) and [oblique polynomials](../oblique/README.md) have their own runners. Lean checks the final assignment contradiction by resolution.
