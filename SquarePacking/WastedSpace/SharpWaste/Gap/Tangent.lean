module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Residual
public import SquarePacking.WastedSpace.SharpWaste.FieldBounds
public import SquarePacking.WastedSpace.SharpWaste.ComponentGradient
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform Lipschitz control of the scaled tangent correction
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- Quadratic Lipschitz gain on the difference, including when the two
angles are much closer to one another than they are to zero. -/
theorem tan_error {δ x y : ℝ} (hs : δ ≤ Real.pi / 8)
    (hx : |x| ≤ δ) (hy : |y| ≤ δ) :
    |(Real.tan x - x) - (Real.tan y - y)| ≤ 4 * δ ^ 2 * |x - y| := by
  let I := Icc (-δ) δ
  have cos (z : ℝ) (hz : z ∈ I) : 1 / 2 ≤ Real.cos z := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z)
      (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi)
      ((abs_le.mpr hz).trans (by linarith [Real.pi_pos]))
    simpa only [Real.cos_pi_div_three, Real.cos_abs] using h
  have dif (z : ℝ) (hz : z ∈ I) : DifferentiableAt ℝ Real.tan z :=
    Real.differentiableAt_tan.mpr (by linarith [cos z hz])
  apply (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le (s := I)
    (f := fun z => Real.tan z - z)
    (fun z hz => (dif z hz).sub differentiableAt_id) _ (abs_le.mp hy) (abs_le.mp hx)
  intro z hz
  have pc : 0 < Real.cos z := by linarith [cos z hz]
  have eq : deriv (fun v => Real.tan v - v) z = Real.sin z ^ 2 / Real.cos z ^ 2 := by
    change deriv (Real.tan - fun v : ℝ => v) z = _
    rw [((dif z hz).hasDerivAt.sub (hasDerivAt_id' z)).deriv,Real.deriv_tan]
    field_simp
    linarith [Real.sin_sq_add_cos_sq z]
  rw [eq,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have c : 1 ≤ 4 * Real.cos z ^ 2 := by nlinarith [cos z hz]
  have s := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hz) 2
  rw [sq_abs] at s
  linarith only [Real.sin_sq_le_sq (x := z),s,mul_le_mul_of_nonneg_left c (sq_nonneg δ)]

def correction (δ : ℝ) (q : UnitSquare) :=
  (Real.tan (signedCap δ q) - signedCap δ q) / δ ^ 2

theorem correction_bounds {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) :
    (∀ q, |correction δ q| ≤ 36) ∧
    ∀ q r, |correction δ q - correction δ r| ≤ 36 * orientationDist q.angle r.angle := by
  constructor
  · intro q
    have h := tan_error hs (abs_signedCap_le hp.le q)
      (show |(0 : ℝ)| ≤ δ by simpa using hp.le)
    simp only [Real.tan_zero,sub_zero] at h
    rw [correction,abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
    have sm : |signedCap δ q| ≤ 1 := (abs_signedCap_le hp.le q).trans (by
      linarith [Real.pi_lt_four])
    linarith [mul_le_mul_of_nonneg_left sm (sq_nonneg δ),sq_nonneg δ]
  intro q r
  rw [correction,correction,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hp),
    div_le_iff₀ (sq_pos_of_pos hp)]
  exact (tan_error hs (abs_signedCap_le hp.le q) (abs_signedCap_le hp.le r)).trans
    ((mul_le_mul_of_nonneg_left (cap_components_le hp hs q r).1 (by positivity)).trans_eq
      (by ring))

end SquarePacking.WastedSpace.SharpWaste.Gap
