module

public import SquarePacking.Deficiency.WallEndpoints.LabelScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Width loss of the enlarged cells

After division by R = E/e the two terms in the selection cost are
bounded by u and 3δ respectively. Both tend to zero. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste

open Filter

theorem width_scales {Y C η : ℝ} (big : 10 ≤ Y) (pc : 0 < C) (tol : 0 < η) :
    ∀ᶠ E : ℝ in atTop,
      let u := E ^ (-1 / 6 : ℝ)
      let e := E ^ (-1 / 3 : ℝ)
      let T := E ^ (1 / 8 : ℝ) + 2 * E ^ (1 / 9 : ℝ)
      let β := E ^ (-1 / 8 : ℝ)
      0 < T ∧ T ≤ (20 * Y + 1) / u ^ 2 ∧ 0 < β ∧
        C * (E / u + T * E / β) ≤ η * (E / e) := by
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).const_mul (3 * C)
  rw [mul_zero] at small
  have half : 0 < η / 2 := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), small.eventually (ge_mem_nhds half),
    ratio half C] with E one h a
  intro u e T β
  have pE : 0 < E := zero_lt_one.trans_le one
  have pu : 0 < u := Real.rpow_pos_of_pos pE _
  have pe : 0 < e := Real.rpow_pos_of_pos pE _
  have pb : 0 < β := Real.rpow_pos_of_pos pE _
  have pt : 0 < T := by unfold T; positivity
  have short : T ≤ 3 * E ^ (1 / 8 : ℝ) := by
    unfold T
    linarith [Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1 / 9 : ℝ) ≤ 1 / 8)]
  have sq : u ^ 2 = e := by
    unfold u e
    rw [← Real.rpow_mul_natCast pE.le]
    norm_num
  refine ⟨pt, ?_, pb, ?_⟩
  · rw [sq, le_div_iff₀ pe]
    have f : E ^ (1 / 8 : ℝ) * e ≤ 1 := by
      unfold e
      rw [← Real.rpow_add pE]
      exact Real.rpow_le_one_of_one_le_of_nonpos one (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right short pe.le, f, big]
  have eq : E ^ (1 / 8 : ℝ) * e / β = E ^ (-(1 / 12 : ℝ)) := by
    unfold e β
    rw [← Real.rpow_add pE, ← Real.rpow_sub pE]
    norm_num
  have b : C * (T * E / β) ≤ η / 2 * (E / e) := by
    calc
      _ ≤ C * (3 * E ^ (1 / 8 : ℝ) * E / β) := by gcongr
      _ = 3 * C * (E ^ (1 / 8 : ℝ) * e / β) * (E / e) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [eq]; exact h) (by positivity)
  change C * E / u ≤ η / 2 * (E / e) at a
  rw [mul_div_assoc] at a
  rw [mul_add]
  linarith only [a, b]

end SquarePacking.Deficiency.WallEndpoints
