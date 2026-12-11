# Planar staircase packing

These fourteen Lean modules are the transitive imports of Evan Daniel’s `UnitSquarePacking.Ryu.packs_ryu_thm12`. They prove Sungjoon Ryu’s planar two-fifths upper bound by constructing explicit square packings. The proof comes from revision `412e53061de276471314532b26aeb777939f2f20` of Daniel’s Square Packing Atlas repository. [Pinned Lean sources](https://github.com/evand/square-packing/tree/412e53061de276471314532b26aeb777939f2f20/lean/Sqpack) · [Atlas account of the construction](https://evand.github.io/square-packing/k2c/)

The local copy uses Lean’s module headers and marks the rotation-defined square as noncomputable. The bridge identifies the two projects’ rotated squares and turns the finite packing witness into a bound on the deletion threshold. [Model comparison and cubic upper bound](../../SquarePacking/CubePacking/Asymptotics/Staircase.lean)

Copyright © 2026 Evan Daniel. These sources retain the MIT license. [License](LICENSE)
