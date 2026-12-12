# Two-face orientation check

Run from the repository root with the pinned Lean toolchain.

```sh
lake exe checkTwoFace
```

This builds the [executable](CheckTwoFace.lean) from Lean core and two project modules. The [integer expressions](../../../SquarePacking/CubePacking/Dichotomy/Expressions.lean) and [adaptive subdivision](../../../SquarePacking/CubePacking/Dichotomy/Grid.lean) are the same definitions used in the mathematical reduction. No witness file, numerical library or search program is needed.

The only finite input is `Dichotomy.Covered`, the assertion that `Dichotomy.check = true`. The checker evaluates `Box.cover 12 Box.root` and exits unsuccessfully if a branch remains open. Each box represents intervals for the two smaller direction cosines. Integer square roots and outward bounds enclose the third. A box closes by order, the nearly horizontal case, a score estimate or one of two inscribed squares. Otherwise the program quarters the box. The adaptive tree has 9,472 leaves. The pass condition is coverage of the root, independent of that count.

For the deduction from this check, run

```sh
lake build SquarePacking.CubePacking.Transfer SquarePacking.CubePacking.WastedVolume
```

[Interval soundness](../../../SquarePacking/CubePacking/Dichotomy/Arithmetic.lean) and [coverage](../../../SquarePacking/CubePacking/Dichotomy/Coverage.lean) show why accepted boxes suffice for every real orientation. The [boundary dichotomy](../../../SquarePacking/CubePacking/Dichotomy.lean) then yields both transfers. The [cap estimate](../../../SquarePacking/CubePacking/Transfer/CapCompensation.lean) follows analytically from the central section and the [ordered section profile](../../../SquarePacking/CubePacking/Sections/WallSections.lean).

The executable checks the finite input outside the kernel. Its result is not installed as an axiom or used to manufacture a Lean proof.
