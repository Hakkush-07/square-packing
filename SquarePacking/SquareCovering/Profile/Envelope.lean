module

public import SquarePacking.SquareCovering.Profile.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The covering envelope and its three ranges -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering

/-- The three costs at side `L` and shortfall `δ` from the next integer.
The first term is the grid cost up to an absolute factor. -/
def envelope (L δ : ℝ) : ℝ :=
  min (L * δ) (max (L ^ (6 / 11 : ℝ) * δ ^ (3 / 11 : ℝ))
    (L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)))

def profile (L : ℝ) := envelope L (⌈L⌉₊ - L)

namespace Profile

variable {L δ : ℝ}

theorem middle_pow (hl : 0 ≤ L) (hd : 0 ≤ δ) :
    (L ^ (6 / 11 : ℝ) * δ ^ (3 / 11 : ℝ)) ^ 11 = L ^ 6 * δ ^ 3 := by
  rw [mul_pow, ← Real.rpow_mul_natCast hl, ← Real.rpow_mul_natCast hd]
  norm_num

theorem outer_pow (hl : 0 ≤ L) (hd : 0 ≤ δ) :
    (L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)) ^ 5 = L ^ 3 * δ ^ 2 := by
  rw [mul_pow, ← Real.rpow_mul_natCast hl, ← Real.rpow_mul_natCast hd]
  norm_num

theorem envelope_nonneg (hl : 0 ≤ L) (hd : 0 ≤ δ) : 0 ≤ envelope L δ := by
  unfold envelope
  positivity

private theorem grid_le (hl : 0 < L) (hd : 0 ≤ δ) (small : δ ≤ L ^ (-(5 / 8) : ℝ)) :
    L * δ ≤ L ^ (6 / 11 : ℝ) * δ ^ (3 / 11 : ℝ) := by
  have x : L ^ 5 * δ ^ 8 ≤ 1 := by
    have e := pow_le_pow_left₀ hd small 8
    rw [← Real.rpow_mul_natCast hl.le] at e
    norm_num [Real.rpow_neg hl.le] at e
    simpa [mul_inv_cancel₀ (pow_pos hl 5).ne'] using
      mul_le_mul_of_nonneg_left e (pow_nonneg hl.le 5)
  apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) (by positivity)
  rw [middle_pow hl.le hd]
  linarith only [mul_le_mul_of_nonneg_left x (show 0 ≤ L ^ 6 * δ ^ 3 by positivity)]

private theorem width_eq (hl : 0 < L) (hd : 0 < δ) :
    L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ) =
    (L ^ (6 / 11 : ℝ) * δ ^ (3 / 11 : ℝ)) * (L ^ (3 / 7 : ℝ) * δ) ^ (7 / 55 : ℝ) := by
  rw [Real.mul_rpow (by positivity) hd.le, ← Real.rpow_mul hl.le, mul_mul_mul_comm,
    ← Real.rpow_add hl, ← Real.rpow_add hd]
  norm_num

theorem first (hl : 0 < L) (hd : 0 ≤ δ) (small : δ ≤ L ^ (-(5 / 8) : ℝ)) :
    envelope L δ = L * δ := min_eq_left ((grid_le hl hd small).trans (le_max_left ..))

theorem middle (hl : 0 < L) (lo : L ^ (-(5 / 8) : ℝ) ≤ δ)
    (hi : δ ≤ L ^ (-(3 / 7) : ℝ)) :
    envelope L δ = L ^ (6 / 11 : ℝ) * δ ^ (3 / 11 : ℝ) := by
  have hd : 0 < δ := (Real.rpow_pos_of_pos hl _).trans_le lo
  rw [Real.rpow_neg hl.le] at hi
  have h : L ^ (3 / 7 : ℝ) * δ ≤ 1 := by
    simpa [mul_inv_cancel₀ (Real.rpow_pos_of_pos hl (3 / 7)).ne'] using
      mul_le_mul_of_nonneg_left hi (Real.rpow_pos_of_pos hl (3 / 7)).le
  unfold envelope
  rw [width_eq hl hd, max_eq_left (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (by positivity) h (by norm_num : (0 : ℝ) ≤ 7 / 55)))]
  apply min_eq_right
  apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) (by positivity)
  have x : 1 ≤ L ^ 5 * δ ^ 8 := by
    have e := pow_le_pow_left₀ (Real.rpow_pos_of_pos hl _).le lo 8
    rw [← Real.rpow_mul_natCast hl.le] at e
    norm_num [Real.rpow_neg hl.le] at e
    simpa [mul_inv_cancel₀ (pow_pos hl 5).ne'] using
      mul_le_mul_of_nonneg_left e (pow_nonneg hl.le 5)
  rw [middle_pow hl.le hd.le]
  linarith only [mul_le_mul_of_nonneg_left x (show 0 ≤ L ^ 6 * δ ^ 3 by positivity)]

theorem last (hl : 1 ≤ L) (lo : L ^ (-(3 / 7) : ℝ) ≤ δ) :
    envelope L δ = L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ) := by
  have l := zero_lt_one.trans_le hl
  have hd : 0 < δ := (Real.rpow_pos_of_pos l _).trans_le lo
  rw [Real.rpow_neg l.le] at lo
  have h : 1 ≤ L ^ (3 / 7 : ℝ) * δ := by
    simpa [mul_inv_cancel₀ (Real.rpow_pos_of_pos l (3 / 7)).ne'] using
      mul_le_mul_of_nonneg_left lo (Real.rpow_pos_of_pos l (3 / 7)).le
  have le := le_mul_of_one_le_right (show 0 ≤ L ^ (6 / 11 : ℝ) * δ ^ (3 / 11 : ℝ) by
    positivity) (Real.one_le_rpow h (by norm_num : (0 : ℝ) ≤ 7 / 55))
  rw [← width_eq l hd] at le
  rw [envelope, max_eq_right le]
  apply min_eq_right
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
  rw [outer_pow l.le hd.le]
  have x : 1 ≤ L ^ 2 * δ ^ 3 := by
    have e := one_le_pow₀ (n := 3) h
    rw [mul_pow, ← Real.rpow_mul_natCast l.le] at e
    apply e.trans
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hl (by norm_num :
      (3 / 7 : ℝ) * ↑(3 : ℕ) ≤ ↑(2 : ℕ))).trans_eq (Real.rpow_natCast _ _)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left x (show 0 ≤ L ^ 3 * δ ^ 2 by positivity)]

end Profile

open Profile Filter

/-- Uniform construction bound. At integers the grid gives equality. -/
theorem profile_upper {L : ℝ} (hl : 10 ^ 80 ≤ L) :
    excess ⊤ L ≤ 3000000000000 * profile L := by
  have hL : 1 ≤ L := by linarith only [hl]
  have l := zero_lt_one.trans_le hL
  let δ := (⌈L⌉₊ : ℝ) - L
  have hd : 0 ≤ δ := sub_nonneg.mpr (Nat.le_ceil _)
  have g : excess ⊤ L ≤ 3 * L * δ := excess_le_grid_gap le_top hL
  unfold profile envelope
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3000000000000)]
  refine le_min (by linarith only [g, mul_nonneg l.le hd]) ?_
  rcases hd.eq_or_lt with z | pos
  · change excess ⊤ L ≤ 3000000000000 * max (L ^ (6 / 11 : ℝ) * δ ^ (3 / 11 : ℝ)) _
    exact (show excess ⊤ L ≤ 0 by rw [← z] at g; linarith only [g]).trans
      (mul_nonneg (by norm_num) (le_max_of_le_left (by positivity)))
  have m := middle_pow l.le pos.le
  have d := outer_pow l.le pos.le
  refine upper hl (δ := δ) rfl (by positivity) ?_ ?_ ?_
  · rw [← m]; gcongr; exact le_max_left ..
  · rw [← d]; gcongr; exact le_max_right ..
  · rcases le_total (L ^ (6 / 11 : ℝ) * δ ^ (3 / 11 : ℝ))
        (L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)) with e | e
    · exact Or.inr (d.symm.trans (congrArg (· ^ 5) (max_eq_right e).symm))
    · exact Or.inl (m.symm.trans (congrArg (· ^ 11) (max_eq_left e).symm))

end SquarePacking.SquareCovering
