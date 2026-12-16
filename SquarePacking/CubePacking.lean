module

public import SquarePacking.CubePacking.Transfer
public import SquarePacking.CubePacking.SixFace
public import SquarePacking.CubePacking.SevenDeletions
public import SquarePacking.CubePacking.WastedVolume

/-! # Finite transfers from square packing to cube packing

* The two-face argument in `Transfer` also controls `WastedVolume` at real sides.
* `SixFace` gives two bounds at integer sides and transfers a planar obstruction
  with `j` deletions to a cubic obstruction with `j + 1` deletions.
* `SevenDeletions` applies the half-strip transfer from side nine and uses the
  weighted-plane covers to extend the cubic interval down to side five.

The transfer proofs take finite inputs checked by `lake exe checkTwoFace` and
`lake exe checkSixFace`. The growth theorems are in `HypercubePacking` for every fixed dimension.
For individual counts see `CubePacking.Finite`.
-/
