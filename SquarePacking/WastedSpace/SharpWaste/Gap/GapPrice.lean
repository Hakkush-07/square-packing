module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OrdinaryPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The initial reading error at compressed gaps is lower order -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real Spans

variable {a x p b S ε η w : ℝ}

theorem turn_lower (pp : 0 < p) (small : p ≤ π) : p ^ 2 ≤ 8 * (1 - cos p) := by
  have low : 1 / 8 ≤ 2 / π ^ 2 := by
    rw [le_div_iff₀ (by positivity : 0 < π ^ 2)]
    nlinarith [pi_lt_four,pi_pos]
  linarith only [cos_le_one_sub_mul_cos_sq ((abs_of_pos pp).trans_le small),
    mul_le_mul_of_nonneg_right low (sq_nonneg p)]

/-- A deleted point pays only at an endpoint of the gap. The factor p³
allows us to use the same (1 - cos p)-weighted deletions as on the mesh. -/
theorem gap_end_price {D : ℝ≥0∞}
    (pa : 0 < a) (ps : 0 < S) (px : 0 < x) (pp : 0 < p) (small : p ≤ π)
    (pb : 0 < b) (sb : b ≤ 1) (tilt : p * x ^ 6 ≤ 2 * √(2 * a))
    (drop : ENNReal.ofReal (1 - cos p) * D ≤
      ENNReal.ofReal (a / x ^ 12 * (S * x ^ 24) + b ^ 3 * (a / x ^ 12 * (S * x ^ 24)))) :
    ENNReal.ofReal (80 * p ^ 3) * (ENNReal.ofReal (8 * 1 * S * x ^ 24) + D) ≤
      ENNReal.ofReal (12800 * √(2 * a) * a * S * x ^ 6) := by
  have trig := turn_lower pp small
  have size : p ^ 2 * x ^ 12 ≤ 8 * a := by
    linarith only [pow_le_pow_left₀ (by positivity) tilt 2,sq_sqrt (by positivity : 0 ≤ 2*a)]
  have raw : ENNReal.ofReal (1 - cos p) * D ≤ ENNReal.ofReal (2 * a * S * x ^ 12) := by
    apply drop.trans
    apply ENNReal.ofReal_le_ofReal
    rw [show a / x ^ 12 * (S * x ^ 24) = a * S * x ^ 12 by field_simp]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ pb.le sb : b ^ 3 ≤ 1)
      (by positivity : 0 ≤ a * S * x ^ 12)]
  rw [mul_add]
  have swap : ENNReal.ofReal (80 * p ^ 3) ≤
      ENNReal.ofReal (640 * p) * ENNReal.ofReal (1 - cos p) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_left trig pp.le])
  apply (add_le_add le_rfl ((mul_le_mul_left swap D).trans
    (le_trans (mul_assoc ..).le (mul_le_mul_right raw _)))).trans
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ p * S * x ^ 12),
    mul_le_mul_of_nonneg_right tilt (by positivity : 0 ≤ a * S * x ^ 6)]

private theorem drift_twice {v : Point → ℝ} {I : Finset ℕ} {A X : ℕ → Set ℝ}
    {c C : ℝ} {V E : ℝ≥0∞} (rate : C ≤ 2 * c) :
    driftPrice v I A X w p C V E ≤ 2 * driftPrice v I A X w p c V 0 + ENNReal.ofReal w * E := by
  have factor : ENNReal.ofReal C ≤ 2 * ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal rate
  have twice : ENNReal.ofReal (2 * C) ≤ 2 * ENNReal.ofReal (2 * c) := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  unfold driftPrice
  rw [zero_add]
  apply (mul_le_mul_right (add_le_add (add_le_add
    (show V ≤ 2 * V by rw [two_mul]; exact le_self_add)
    (add_le_add le_rfl (mul_le_mul_left factor _))) (mul_le_mul_left twice _)) _).trans
  exact le_of_eq (by ring)

theorem gap_drift_price {d : ℕ} {I : Finset ℕ} {A X : ℕ → Set ℝ} {v : Point → ℝ}
    {E : ℝ≥0∞}
    (pa : 0 < a) (ps : 0 < S) (ne : 0 ≤ ε) (na : 0 ≤ η) (px : 0 < x) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (count : (I.card : ℝ) ≤ 2 * a * S * d * x ^ 12)
    (anchors : ∀ i ∈ I, volume (A i) ≤ ENNReal.ofReal (η * x ^ 24))
    (points : ∀ i ∈ I, volume (X i) ≤ ENNReal.ofReal (x ^ 30))
    (flux : (∫⁻ t, lineFlux v t) ≤ ENNReal.ofReal (x ^ 24))
    (ends : E ≤ ENNReal.ofReal (12800 * √(2 * a) * a * S * x ^ 6))
    (low : lowPrice a S ε η x d ≤ b)
    (large : 25600 * √(2 * a) * S ≤ b * x ^ 6) :
    driftPrice v I A X w (4 * p) (48 * p ^ 2 * (4 * a / x ^ 12))
      (ENNReal.ofReal (10 * √(2*a) * ε * x ^ 12)) E ≤ ENNReal.ofReal (3 * b ^ 3 * x ^ 24) := by
  have rate : 48 * p ^ 2 * (4 * a / x ^ 12) ≤
      2 * (4 * p * (48 * √(2*a) * a / x ^ 18)) := by
    field_simp
    simpa only [mul_comm a 2] using tilt
  apply (drift_twice rate).trans
  apply (add_le_add (mul_le_mul_right (low_scale pa ps ne na px pp tilt window count
    anchors points flux) _) (mul_le_mul' (ENNReal.ofReal_le_ofReal window) ends)).trans
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by unfold lowPrice; positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show 2 * b ^ 2 * x ^ 12 / a * (12800 * √(2*a) * a * S * x ^ 6) =
    25600 * √(2*a) * S * (b ^ 2 * x ^ 18) by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ b ^ 2 * x ^ 18),
    mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ b ^ 2 * x ^ 24)]

end SquarePacking.WastedSpace.SharpWaste.Gap
