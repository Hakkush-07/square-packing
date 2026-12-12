# Oblique patch inequalities

[17-cube argument](../../../results/finite-cube-packing.md#seventeen-cubes-and-the-42-marks) · [Verification guide](../../../docs/verification.md)

From the repository root, run

```sh
bash verification/external/oblique/verify.sh
```

This builds and runs `checkOblique` with the pinned Lean toolchain. The executable uses Lean's core library and exact integer arithmetic. It evaluates the same [Boolean](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Check.lean) named by [`Patch.Oblique.Certificate.checked`](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Certificate.lean). A failed check exits with a nonzero status. The geometric proof takes that equality as an explicit hypothesis. No global instance supplies it.

## What the checker verifies

After the half-angle substitutions, one of two polynomial lower bounds must be nonnegative throughout the unit cube. The [forward and backward forms](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Forms.lean) and [wide-offset variant](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Extra.lean) are shared between the integer computation and the real inequalities.

| Sign pair | Bisection leaves |
| --- | ---: |
| [Positive](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Positive.lean) | 24 |
| [Negative](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Negative.lean) | 19 |
| [Ordered](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Ordered.lean) | 24 |
| [Plus](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Plus.lean) | 16 |
| [Minus](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Minus.lean) | 36 |

For each pair, the checker expands both tables in the unnormalized tensor Bernstein basis of degrees $(4,8,2)$ and subtracts the corresponding symbolic forms. Both differences must cancel exactly, including every monomial in the forms. Lean proves the [coefficient comparison](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Polynomial.lean) sound.

The checker then visits both halves at every split of the recorded tree. It uses [integer formulas](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Arithmetic.lean) for the three possible [changes of variable](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Cut.lean). At each leaf the two nonnegative integer weights must have positive sum, and their linear combination must have all 135 coefficients nonnegative. Since the basis functions are nonnegative on the unit cube, the two bounds cannot both be negative there. [Tree.sound](../../../SquarePacking/CubePacking/SideThree/Patch/Oblique/Tree.lean) proves this implication for the whole subdivision.

The [optional generator](../../generators/seventeen/seventeen_oblique.py) proposes coefficient tables and bisections. Its output is included in the five input modules above. Verification does not run the generator.
