# Lean proofs by Evan Daniel

## Adding squares to an integer grid

The six modules and the library root in `above-int/` are copied verbatim from Daniel’s `lean-above-int` package at `dcf08a68d1a1e1c7f17a62fa3dfcf3c58391e532`. They use the packing model in this repository and prove the signed tile estimate, slit stability and the above-integer lower bounds in issue #1245. Lake builds these sources against the local library. They share the MIT notice below. [Pinned source](https://github.com/evand/square-packing/tree/dcf08a68d1a1e1c7f17a62fa3dfcf3c58391e532/lean-above-int) · [Issue #1245](https://github.com/jlevy/squares/issues/1245)

## Planar staircase packing

These fourteen Lean modules are the transitive imports of Evan Daniel’s `UnitSquarePacking.Ryu.packs_ryu_thm12`. They prove Sungjoon Ryu’s planar two-fifths upper bound by constructing explicit square packings. The proof comes from revision `412e53061de276471314532b26aeb777939f2f20` of Daniel’s Square Packing Atlas repository. [Pinned Lean sources](https://github.com/evand/square-packing/tree/412e53061de276471314532b26aeb777939f2f20/lean/Sqpack) · [Atlas account of the construction](https://evand.github.io/square-packing/k2c/)

The local copy uses Lean’s module headers and marks the rotation-defined square as noncomputable. The bridge identifies the two projects’ rotated squares and turns the finite packing witness into a bound on the deletion threshold. [Model comparison and cubic upper bound](../../SquarePacking/CubePacking/Asymptotics/Staircase.lean)

Copyright © 2026 Evan Daniel. These sources retain the MIT license. [License](LICENSE)
