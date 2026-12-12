module

public import SquarePacking.CubePacking.Deficiency
public import SquarePacking.Piercing.Eleven
public import SquarePacking.Piercing.Jump.Necessary

/-! # Small cube counts and the first cube beyond a grid

Closed piercing sets give the lower bounds by separating any strictly smaller
packing. For nine and ten cubes the matching construction uses two layers of
five squares, each with a diamond in the gap between four grid squares.
-/

public section
noncomputable section

namespace SquarePacking.CubePacking

open Piercing

/-- The m³ grid marks suffice at the stated side. One more tile needs
at least this much room, allowing arbitrary rotations. -/
theorem minimumSide_grid_succ_lower {m : ℕ} (hm : 1 ≤ m) :
    2 + ((m : ℝ) - 1) / Real.sqrt 2 ≤ minimumSide (m ^ 3 + 1) :=
  le_minimumSide_of_closedNumber_lt (d := 3)
    (Nat.lt_succ_of_le (closedNumber_le_grid (.inr rfl) hm le_rfl))

theorem minimumSide_eq_two_of_le_eight {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 8) :
    minimumSide n = 2 := by
  have lower : 2 ≤ minimumSide 2 := by
    simpa using minimumSide_grid_succ_lower (m := 1) le_rfl
  have full : minimumSide 8 = 2 := by simpa using minimumSide_cube 2
  exact le_antisymm ((minimumSide_mono hi).trans_eq full) (lower.trans (minimumSide_mono lo))

theorem strictPackingNumber_two_eq_one : strictPackingNumber 2 = 1 := by
  have h (n : ℕ) (hn : n ≤ 8) : minimumSide n = 2 ↔ strictPackingNumber 2 < n := by
    simpa using minimumSide_eq_integer_iff (k := 2) (by decide) hn
  have upper := (h 2 (by decide)).mp (minimumSide_eq_two_of_le_eight le_rfl (by decide))
  have lower : ¬ strictPackingNumber 2 < 1 := by
    intro lt
    have one : minimumSide 1 = 1 := by simpa using minimumSide_cube 1
    have bad := one.symm.trans ((h 1 (by decide)).mpr lt)
    norm_num at bad
  omega

theorem cStar_two_eq_six : cStar 2 = 6 := by
  norm_num [cStar, packingDeficiency, strictPackingNumber_two_eq_one]

/-- Friedman's two layers of five unit squares give ten unit cubes. -/
theorem ten_cube_packing : Nonempty (Packing (Fin 10) (2 + 1 / Real.sqrt 2)) := by
  have P := (Jump.gridDiamondPacking (d := 2) (m := 2) le_rfl le_rfl).product
    (HypercubePacking.integerGrid 1 2)
  rw [max_eq_left (le_add_of_nonneg_right Jump.radius_pos.le)] at P
  exact ⟨P.ofEmbedding (Fintype.equivOfCardEq (by simp)).toEmbedding⟩

/-- The same side is optimal for nine cubes and for ten. -/
theorem minimumSide_nine_ten {n : ℕ} (lo : 9 ≤ n) (hi : n ≤ 10) :
    minimumSide n = 2 + 1 / Real.sqrt 2 := by
  have lower : 2 + 1 / Real.sqrt 2 ≤ minimumSide 9 := by
    convert minimumSide_grid_succ_lower (m := 2) (by decide) using 1
    norm_num
  have upper : minimumSide 10 ≤ 2 + 1 / Real.sqrt 2 :=
    csInf_le (s := feasibleSides 10) ⟨0, fun _ h => h.1⟩ ⟨by positivity, ten_cube_packing⟩
  exact le_antisymm ((minimumSide_mono hi).trans upper) (lower.trans (minimumSide_mono lo))

/-- Eleven marks suffice at the slightly larger side 2.708. -/
theorem minimumSide_twelve_lower : 2.708 ≤ minimumSide 12 :=
  le_minimumSide_of_closedNumber_lt (d := 3) (Nat.lt_succ_of_le closedNumber_three_le_eleven)

theorem minimumSide_twenty_eight_lower : 2 + Real.sqrt 2 ≤ minimumSide 28 := by
  have bound := minimumSide_grid_succ_lower (m := 3) (by decide)
  norm_num at bound
  exact bound

theorem minimumSide_sixty_five_lower : 2 + 3 / Real.sqrt 2 ≤ minimumSide 65 := by
  have bound := minimumSide_grid_succ_lower (m := 4) (by decide)
  norm_num at bound
  exact bound

end SquarePacking.CubePacking
