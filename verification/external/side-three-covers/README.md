# Finite covers for 19 and 17 cubes

[Finite cube packings](../../../results/finite-cube-packing.md) · [Verification guide](../../../docs/verification.md) · [Witness generators](../../generators/README.md)

From the repository root, run the orientation check for the 19-cube argument with

```sh
bash verification/external/side-three-covers/verify.sh orientation
```

Run all five checks used in the 17-cube argument with

```sh
bash verification/external/side-three-covers/verify.sh
```

The runner builds the finite tests, then runs [VerifyOrientation.lean](VerifyOrientation.lean) and, for 17 cubes, [Verify.lean](Verify.lean) with the pinned Lean toolchain. After a full library build, set `SQPACK_SKIP_BUILD=1` to skip the build step. The committed text witnesses suffice to run every test. The Python generators search for witnesses and are optional.

## What the runner establishes

The following names are relative to `SquarePacking.CubePacking.Seventeen`. Each `Cover` is a proposition used as a hypothesis. The runner executes the very same arithmetic definitions used by the Lean reductions. Its success supplies computational evidence for those hypotheses. It produces no proof term or global instance.

| Witness | Cover hypothesis | Branches | Leaves |
| --- | --- | ---: | ---: |
| [orientation.txt](orientation.txt) | [Orientation.Cover](../../../SquarePacking/CubePacking/SideThree/Orientation/Certificate.lean) | 1 | 2,481 |
| [triangle.txt](triangle.txt) | [Patch.Triangle.Cover](../../../SquarePacking/CubePacking/SideThree/Patch/Triangle/Certificate.lean) | 1 | 6,962 |
| [transverse.txt](transverse.txt) | [Transverse.Cover](../../../SquarePacking/CubePacking/SideThree/Transverse/Certificate.lean) | 12 | 191 |
| [face.txt](face.txt) | [FaceTest.Cover](../../../SquarePacking/CubePacking/Seventeen/FaceTest/Certificate.lean) | 13 | 576 |
| [segments.txt](segments.txt) | [EdgeSegments.Cover](../../../SquarePacking/CubePacking/Seventeen/EdgeSegments/Certificate.lean) | 4 | 101 |

### The two subdivision traces

For [orientation](../../../SquarePacking/CubePacking/SideThree/Orientation/Test.lean), the characters `b c h` select a coordinate to bisect. A dot requests the rational terminal test. For [triangle](../../../SquarePacking/CubePacking/SideThree/Patch/Triangle/Test.lean), the split characters are `x y z`. A minus sign excludes a box from the unit sphere, and `a` through `j` select positive vertex weights. Each file describes one binary tree in preorder. Whitespace separates lines for readability.

The runner calls the shared [subdivision traversal](../../../SquarePacking/Verification/Subdivision.lean) with depth budget 64 and the full root box. It requires success with an empty suffix. For both traces the Lean lemma `cover_of_trace` turns precisely that condition into the corresponding cover. The orientation check uses exact rational operations, including validation of the square root bounds by squaring. The triangle check uses integers.

### Integer separating combinations

Each row of the last three files gives a preorder tree for one branch. The corresponding `branchAt` function in the linked certificate file fixes the branch order and the size of the index set. A token `x`, `y` or `z` splits the current box along one of the three parameter axes. A dot and five nonnegative integers specify the multipliers at a leaf. The runner rejects malformed trees, leftover tokens and incorrect row counts.

The runner evaluates [Transverse.Tree.check](../../../SquarePacking/CubePacking/SideThree/Transverse/Test.lean), [FaceTest.check](../../../SquarePacking/CubePacking/Seventeen/FaceTest/Test.lean) or [EdgeSegments.check](../../../SquarePacking/CubePacking/Seventeen/EdgeSegments/Test.lean) at the full root for every index. Each test checks both children at every split and all required integer coefficient inequalities at every leaf. The counts above describe the supplied witnesses. Success depends on the inequalities themselves.

The 17-cube proof also uses a separate [oblique certificate](../oblique/README.md) and the [four groups of geometric checks](../side-three/README.md). These five covers alone do not imply the 17-cube result.
