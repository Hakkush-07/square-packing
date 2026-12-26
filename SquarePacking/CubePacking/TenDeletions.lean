module

public import SquarePacking.CubePacking.SixFace
public import SquarePacking.Finite.EightDeletions

/-! # Ten deletions from a cubic grid

The planar theorem combines the five local certificates at sides 17–21 with
cited results at 16, 22, 23 and from 24 onward. The only additional input is
the half-strip replay. For one side, use `minimumSide_cube_sub_ten_of_planar`.
-/

@[expose] public section

namespace SquarePacking.CubePacking

open SquarePacking.Finite.EightDeletions

variable (half : SixFace.Replay .halfStrip)
    {w17 : Witness 17} {w18 : Witness 18}
    {w19 : Table 19 48} {w20 : Table 20 24} {w21 : Table 21 24}
    (mass17 : w17.mass = 280378745800) (cover17 : w17.Covers)
    (mass18 : w18.mass = 315326047760) (cover18 : w18.Covers)
    (mass19 : w19.mass = 3493142014025008) (cover19 : w19.Covers)
    (mass20 : w20.mass = 969767858077376) (cover20 : w20.Covers)
    (mass21 : w21.mass = 1071195987314708) (cover21 : w21.Covers)
    (side16 : SquarePacking.minimumSide 248 = 16)
    (side22 : SquarePacking.minimumSide 476 = 22) (side23 : SquarePacking.minimumSide 521 = 23)
    (large : ∀ k : ℕ, 24 ≤ k → SquarePacking.minimumSide (k ^ 2 - 8) = k)

include half mass17 cover17 mass18 cover18 mass19 cover19 mass20 cover20 mass21 cover21
  side16 side22 side23 large

theorem ten_le_cStar {k : ℕ} (hk : 16 ≤ k) : 10 ≤ cStar k :=
  ten_le_cStar_of_planar_eight half (by omega)
    (SquarePacking.Finite.minimumSide_eight_deletions mass17 cover17 mass18 cover18
      mass19 cover19 mass20 cover20 mass21 cover21 side16 side22 side23 large hk)

theorem minimumSide_ten_deletions_interval {k n : ℕ} (hk : 16 ≤ k)
    (lo : k ^ 3 - 10 ≤ n) (hi : n ≤ k ^ 3) : minimumSide n = k :=
  minimumSide_interval_of_le_cStar (by omega) (ten_le_cStar half mass17 cover17 mass18 cover18
    mass19 cover19 mass20 cover20 mass21 cover21 side16 side22 side23 large hk) lo hi

theorem minimumSide_ten_deletions {k : ℕ} (hk : 16 ≤ k) : minimumSide (k ^ 3 - 10) = k :=
  minimumSide_ten_deletions_interval half mass17 cover17 mass18 cover18 mass19 cover19
    mass20 cover20 mass21 cover21 side16 side22 side23 large hk le_rfl (Nat.sub_le ..)

theorem eleven_le_packingDeficiency {k : ℕ} (hk : 16 ≤ k) : 11 ≤ packingDeficiency k := by
  rw [packingDeficiency_eq_cStar_add_one (by omega)]
  exact Nat.succ_le_succ (ten_le_cStar half mass17 cover17 mass18 cover18
    mass19 cover19 mass20 cover20 mass21 cover21 side16 side22 side23 large hk)

end SquarePacking.CubePacking
