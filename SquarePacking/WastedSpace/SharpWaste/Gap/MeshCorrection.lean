module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The angular correction at the observation scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

variable {S a x η ε ρ p τ b e : ℝ}

/-- The number of steps multiplies the quadratic tilt correction.
The clock stride is chosen large enough that η is small even compared
to the observation increment ε. -/
theorem mesh_correction (pa : 0 < a) (px : 1 ≤ x) (nh : 0 ≤ η)
    (rate : (1 - cos p) * x ^ 12 ≤ 4 * a)
    (tilt : p ^ 2 * x ^ 12 ≤ 8 * a) (small : τ ≤ η) :
    (1 - cos p) * widthSlack (τ * x ^ 12) (η * x ^ 24) (4 * p) ≤
      4 * a * (1 + 384 * a) * η := by
  have pos := zero_lt_one.trans_le px
  have a' : τ * x ^ 12 ≤ η * x ^ 24 := by
    apply (mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ x ^ 12)).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ px (by decide : 12 ≤ 24)) nh
  have sub : widthSlack (τ * x ^ 12) (η * x ^ 24) (4 * p) ≤
      (1 + 384 * a) * η * x ^ 12 := by
    unfold widthSlack
    have h := mul_le_mul_of_nonneg_left a' (sq_nonneg p)
    have k := mul_le_mul_of_nonneg_right tilt (show 0 ≤ η * x ^ 12 by positivity)
    linarith only [h,k,mul_le_mul_of_nonneg_right small (pow_nonneg pos.le 12)]
  apply (mul_le_mul_of_nonneg_left sub (sub_nonneg.mpr (cos_le_one p))).trans
  linarith only [mul_le_mul_of_nonneg_right rate (show 0 ≤ (1 + 384 * a) * η by positivity)]

theorem mesh_scale (pa : 0 < a) (ps : 0 < S) (px : 1 ≤ x) (nh : 0 ≤ η)
    (nt : 0 ≤ τ) (pe : 0 < ε) (pr : ε ≤ ρ) (sr : ρ ≤ 1 / 100) (sl : 100 * ρ ≤ b ^ 3)
    (pp : 0 < p) (tilt : p * x ^ 6 ≤ 2 * √(2 * a))
    (rate : (1 - cos p) * x ^ 12 ≤ (1 + ρ) * a)
    (small : τ ≤ η) (thin : 4 * η ≤ ρ * S)
    (fine : 4 * a * (1 + 384 * a) * η ≤ ρ * ε) (clock : e ≤ ρ * ε) :
    VariationScale p S x η (η * x ^ 24) (τ * x ^ 12) (η * x ^ 24) ε e b
      (a / x ^ 12 * (S * x ^ 24)) ρ := by
  have pos := zero_lt_one.trans_le px
  have hi : (1 - cos p) * x ^ 12 ≤ 4 * a := by
    linarith only [rate,mul_le_mul_of_nonneg_right sr pa.le,pa]
  have sq : p ^ 2 * x ^ 12 ≤ 8 * a := by
    have h := pow_le_pow_left₀ (by positivity) tilt 2
    rw [mul_pow (2 : ℝ),sq_sqrt (by positivity)] at h
    linarith only [h]
  have eq : a / x ^ 12 * (S * x ^ 24) = a * S * x ^ 12 := by field_simp
  have bounds : (1 - cos p) * (η * x ^ 24) ≤ ρ * (a / x ^ 12 * (S * x ^ 24)) := by
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ η * x ^ 12 by positivity),
      mul_le_mul_of_nonneg_right thin (show 0 ≤ a * x ^ 12 by positivity)]
  have err := (mesh_correction pa px nh hi sq small).trans fine
  refine ⟨by positivity,pe,pr,sr,sl,?_,bounds,bounds,bounds,err,?_,clock⟩
  · rw [eq]
    linarith only [mul_le_mul_of_nonneg_right rate (show 0 ≤ S * x ^ 12 by positivity)]
  refine le_trans ?_ err
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (by positivity))) (sub_nonneg.mpr (cos_le_one _))

end SquarePacking.WastedSpace.SharpWaste.Gap
