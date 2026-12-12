# Computational checks for seventeen cubes

[Finite cube packings](../../../results/finite-cube-packing.md#scope-of-verification) · [Verification guide](../../../docs/verification.md) · [CI workflow](../../../.github/workflows/verify.yml)

The proof that $s_3(17)=3$ uses four groups of geometric tests. The programs check finite families of inequalities. Each guide explains the reduction to the program and any cases treated analytically. The [Lean reduction](../../../SquarePacking/CubePacking/Seventeen.lean#L51) names the local statements required for the conclusion.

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

The interval programs do not produce Lean proof terms. In particular, checking their output cannot establish that the geometric case splits are exhaustive, that each list of forbidden points follows from the stated hypotheses, or that every analytic exception is valid. The guides identify these steps for mathematical review. The final [discrete contradiction for 17 cubes](../../../SquarePacking/CubePacking/Seventeen/Obstructions.lean#L26) is already checked by Lean.

## Reading the code

- The [vertical frame code](common/vertical.hpp) uses scale $10^8$ and a common sign enumeration and height elimination. The motion test also intersects rational intervals for time using exact cross products.
- The [point assignment search](common/search.hpp) uses [intervals at scale $10^7$](common/interval.hpp). The five callers specify required and forbidden points in thousandths. The shared search tries possible violated faces, updates intrinsic coordinate bounds and subdivides the orientation if any assignment survives. The junction test uses the same interval arithmetic.
- [Transverse and shield estimates](common/dyadic.hpp) use scale $2^{26}$. The [additional chord check](propagation/check.cpp) uses scale $10^8$ and a different ordering of the axes.
- [Small-centre boxes](common/centres.py) use Python integers at scale $10^5$. Both halves of each split include the dividing plane.

All scales are fixed within each program. For C++ multiplication the minimum and maximum of the four endpoint products enclose the product interval. The programs round the lower endpoint down and the upper endpoint up, sometimes allowing one additional grid unit. For a signed numerator, subtracting or adding the scale minus one before C++ division toward zero is conservative even when it widens the interval. Trigonometric bounds use rational half-angle formulas. The runner enables fatal checks for undefined behaviour, including signed overflow, throughout each C++ traversal.

The point tables and reference counts come from the original computations for the seventeen- and eighteen-cube arguments. The [finite covers](../side-three-covers/README.md) and [oblique polynomials](../oblique/README.md) have their own runners. Lean checks the final assignment contradiction by resolution.
