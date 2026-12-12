module

public import SquarePacking.Piercing.Transfer
public import SquarePacking.Piercing.Grid
public import SquarePacking.Piercing.Grid.Plane
public import SquarePacking.Piercing.Jump
import Mathlib.Tactic.Linarith

/-! # Exact grid intervals and the gap above eight in dimension three -/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

open HypercubePacking

variable {d m : ℕ} {L : ℝ}

/-- One regular array works for the entire range of sides in each dimension. -/
theorem closedNumber_le_grid (hd : d = 2 ∨ d = 3) (hm : 1 ≤ m)
    (hl : L ≤ 2 + ((m : ℝ) - 1) / Real.sqrt 2) : closedNumber d L ≤ m ^ d := by
  rcases hd with rfl | rfl
  · obtain ⟨S, hc, h⟩ := square_grid hm hl
    exact (IsUnavoidable.bound h).trans hc
  · obtain ⟨S, hc, h⟩ := cube_grid hm hl
    exact (IsUnavoidable.bound h).trans hc

theorem closedNumber_eq_one (hd : d = 2 ∨ d = 3) (hL : 1 ≤ L) (hu : L ≤ 2) :
    closedNumber d L = 1 := by
  have h := closedNumber_le_grid hd (m := 1) (by decide) (L := L) (by simpa using hu)
  exact le_antisymm (by simpa using h) (one_le_closedNumber d hL)

/-- Above m the aligned tiles give a matching lower bound. -/
theorem closedNumber_eq_grid (hd : d = 2 ∨ d = 3) (hm : 1 ≤ m) (hL : (m : ℝ) < L)
    (hu : L ≤ 2 + ((m : ℝ) - 1) / Real.sqrt 2) : closedNumber d L = m ^ d :=
  le_antisymm (closedNumber_le_grid hd hm hu) (grid_le_closedNumber d hL)

/-- At the left endpoint interior marks still have to meet every open grid cell. -/
theorem interiorNumber_eq_grid (hd : d = 2 ∨ d = 3) (hm : 1 ≤ m) (hu : m ≤ 4) :
    interiorNumber d m = m ^ d := by
  have hp := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have hr : (m : ℝ) < 2 + ((m : ℝ) - 1) / Real.sqrt 2 := by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hp]
    have hu' : (m : ℝ) ≤ 4 := by exact_mod_cast hu
    have h₂ : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt] <;> norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr (Real.one_le_sqrt.mpr
      (by norm_num : (1 : ℝ) ≤ 2)))]
  exact le_antisymm ((interiorNumber_le_closedNumber d (Nat.cast_nonneg _) hr).trans
    (closedNumber_le_grid hd hm le_rfl)) (grid_le_interiorNumber d m)

theorem closedNumber_three_eq_eight (hl : 2 < L) (hu : L ≤ 2 + 1 / Real.sqrt 2) :
    closedNumber 3 L = 8 := by
  simpa using closedNumber_eq_grid (d := 3) (m := 2) (.inr rfl) (by decide)
    (L := L) (by simpa using hl) (by norm_num at hu ⊢; exact hu)

theorem five_le_closedNumber (hl : 2 + 1 / Real.sqrt 2 < L) : 5 ≤ closedNumber 2 L := by
  obtain ⟨S, h, hc⟩ := closedNumber_attained 2 L
  exact (five_le_card hl S h).trans_eq hc

theorem eleven_le_closedNumber (hl : 2 + 1 / Real.sqrt 2 < L) : 11 ≤ closedNumber 3 L := by
  obtain ⟨S, h, hc⟩ := closedNumber_attained 3 L
  exact (eleven_le_card hl S h).trans_eq hc

/-- Nine and ten never occur as closed piercing numbers in dimension three. -/
theorem closedNumber_three_gap (L : ℝ) : closedNumber 3 L ≤ 8 ∨ 11 ≤ closedNumber 3 L := by
  rcases le_or_gt L (2 + 1 / Real.sqrt 2) with h | h
  · left
    exact closedNumber_le_grid (.inr rfl) (m := 2) (by decide) (by norm_num at h ⊢; exact h)
  · exact .inr (eleven_le_closedNumber h)

theorem eleven_le_interiorNumber_endpoint :
    11 ≤ interiorNumber 3 (2 + 1 / Real.sqrt 2) := by
  obtain ⟨ε, he, h⟩ := right_plateau 3 (L := 2 + 1 / Real.sqrt 2) (by positivity)
  have hlt := lt_add_of_pos_right (2 + 1 / Real.sqrt 2) he
  exact (eleven_le_closedNumber hlt).trans_eq (h _ ⟨hlt, le_rfl⟩).1

end SquarePacking.Piercing
