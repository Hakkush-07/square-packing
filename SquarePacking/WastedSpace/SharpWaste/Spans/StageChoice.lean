module

public import SquarePacking.WastedSpace.SharpWaste.Spans.CommonScale
public import SquarePacking.WastedSpace.SharpWaste.Charging.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fix the budget tolerance before choosing the board

The stage index controls the width loss, the tilt cutoff and the price
of an internal end. The side length only enters after these are fixed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging FourAngles

def stageLoss (C : ℝ) (j : ℕ) : ℝ :=
  max (multiplier (1 - 5 * (j : ℝ)⁻¹) (j : ℝ)⁻¹ (j : ℝ)⁻¹ - 2) 0 * C +
    25 * (2 * (diskArea 200).toReal * C) * ((j : ℝ) / (j : ℝ) ^ 3)

theorem stage_loss (C : ℝ) : Tendsto (stageLoss C) atTop (nhds 0) := by
  have grow : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp grow
  have mass : Tendsto (fun j : ℕ => 1 - 5 * (j : ℝ)⁻¹) atTop (nhds 1) := by
    simpa using (inv.const_mul 5).const_sub 1
  have loss := ((multiplier_limit mass inv inv).sub_const 2).max
    (tendsto_const_nhds (x := (0 : ℝ)))
  simpa only [sub_self,max_self,zero_mul,mul_zero,add_zero] using!
    (loss.mul_const C).add
      ((cubic_reset grow).const_mul (25 * (2 * (diskArea 200).toReal * C)))

theorem accuracy_choice {h : ℝ} (ph : 0 < h) :
    ∃ t > (0 : ℝ), ∀ α ≤ t, α ≤ 1 / 4 ∧ 36 * (1 + 12 * Real.pi) * α ≤ h := by
  have p : 0 < 36 * (1 + 12 * Real.pi) := by positivity
  refine ⟨min (1/4) (h / (36 * (1 + 12 * Real.pi))), lt_min (by norm_num)
    (div_pos ph p), fun α small => ⟨small.trans (min_le_left ..),?_⟩⟩
  exact (le_div_iff₀' p).mp (small.trans (min_le_right ..))

def rootScale (L : ℝ) : ℝ := L ^ (1 / 30 : ℝ)

theorem root_grows {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => rootScale ((k : ℝ) + a)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right ha.le) tendsto_natCast_atTop_atTop)

theorem root_laws {L : ℝ} (hl : 1 ≤ L) :
    let x := rootScale L
    let δ := L ^ (-(1 / 20) : ℝ)
    L = x ^ 30 ∧ L ^ (3 / 5 : ℝ) = x ^ 18 ∧ 1 / x ^ 2 ≤ δ ∧ δ ≤ 1 / x := by
  have p := zero_le_one.trans hl
  dsimp [rootScale]
  rw [← Real.rpow_mul_natCast p, ← Real.rpow_mul_natCast p, ← Real.rpow_mul_natCast p,
    one_div (L ^ (_ : ℝ)),one_div (L ^ (_ : ℝ)), ← Real.rpow_neg p, ← Real.rpow_neg p]
  refine ⟨?_,?_, Real.rpow_le_rpow_of_exponent_le hl ?_, Real.rpow_le_rpow_of_exponent_le hl ?_⟩
  all_goals norm_num

end SquarePacking.WastedSpace.SharpWaste.Spans
