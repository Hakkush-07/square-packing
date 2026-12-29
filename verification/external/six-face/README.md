# Six-face orientation checks

The two [six-face transfers](../../../SquarePacking/CubePacking/SixFace.lean) use
different wall estimates. Each one needs its own finite check. Run both from
the repository root with the pinned Lean toolchain.

```sh
bash verification/external/six-face/verify.sh
```

The script runs `lake exe checkSixFace`. The executable depends only on Lean
core and the project's arithmetic modules. A successful run prints

```text
verification/external/six-face/half-strip.txt passed (2044 leaves)
verification/external/six-face/one-plane.txt passed (10408 leaves)
```

| Input | Maximum depth | Lean hypothesis | Transfer |
| --- | ---: | --- | --- |
| [Half-strip tree](half-strip.txt) | 9 | `SixFace.Replay .halfStrip` | `cStar_transfer_halfStrip`, the [factor $7/6$](../../../SquarePacking/CubePacking/SixFace.lean#L138) and [offset](../../../SquarePacking/CubePacking/SixFace.lean#L148) for $c_2^\ast(k)\ge2$, and the [full integer bound](../../../SquarePacking/CubePacking/SixFace.lean#L98) for [nine, ten and eleven cubic deletions](../../../docs/cubic-asymptotics.md#nine-ten-and-eleven-deletions-from-a-cubic-grid) |
| [One-plane tree](one-plane.txt) | 12 | `SixFace.Replay .onePlane` | `cStar_transfer_onePlane` and, with the planar lower bound, the [cubic lower limit](../../../SquarePacking/CubePacking/Asymptotics/DeletionLower.lean#L53) |

## What the executable checks

Each file is a UTF-8 preorder traversal of a quadtree. Whitespace is ignored.
The root spans the two smaller sorted direction cosines in $[0,1]^2$.
A `+` splits the box into four children in lower/lower, lower/upper,
upper/lower, upper/upper order. Each other character specifies a leaf test.

- `O` excludes an impossible orientation and `N` identifies an orientation
  close to an axis.
- `C` tests the cap directly. `F`, `A` and `D` test the flat, aligned and
  diagonal sections.
- Any other code point $u$ gives the rational rotation parameter $(u-309)/128$.

The [runner](CheckSixFace.lean) passes the symbols to the same
[`SixFace.check`](../../../SquarePacking/CubePacking/SixFace/Certificate.lean)
that appears in `SixFace.Replay`. It uses exact integer and rational arithmetic.
The check fails on a rejected leaf, a split beyond the depth bound, a missing child
or leftover symbols. The runner also checks the expected number of leaves as a
consistency check.

## What the proof establishes

The finite hypothesis says there exists an input accepted by `SixFace.check`.
Lean proves that success implies a complete cover, that each
[accepted box](../../../SquarePacking/CubePacking/SixFace/Soundness.lean)
satisfies the corresponding [wall estimate](../../../SquarePacking/CubePacking/SixFace/WallTest.lean),
and that these estimates give the [transfer inequalities](../../../SquarePacking/CubePacking/SixFace/Transfer.lean).
The compiled execution checks the two witnesses externally. It supplies no
proof term to the kernel. To check the mathematical implications, run
`lake build SquarePacking.CubePacking.SixFace`.
