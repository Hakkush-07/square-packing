module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Localization
public import SquarePacking.WastedSpace.SharpWaste.Typical.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Testing the two thresholds of the high profiles
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- The two threshold positions are h and P-h, where h = ζP. -/
def truncate (P h v : ℝ) := min 1 (max 0 ((v - h) / (P - 2 * h)))

variable {P h v : ℝ}

theorem truncate_low (sep : 2 * h < P) (small : v ≤ h) : truncate P h v = 0 := by
  rw [truncate,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr small)
    (sub_nonneg.mpr sep.le)), min_eq_right zero_le_one]

theorem truncate_high (sep : 2 * h < P) (big : P - h ≤ v) : truncate P h v = 1 := by
  rw [truncate,min_eq_left (le_max_of_le_right ((le_div_iff₀ (sub_pos.mpr sep)).mpr
    (by linarith)))]

theorem truncate_variation (sep : 2 * h < P) (v w : ℝ) :
    (P - 2 * h) * |truncate P h v - truncate P h w| ≤ |v - w| := by
  have step (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
    rw [abs_le]
    have l := neg_le_abs (a - b)
    have u := le_abs_self (a - b)
    have n := abs_nonneg (a - b)
    simp only [min_def,max_def]
    split_ifs <;> constructor <;> linarith
  rw [mul_comm, ← le_div_iff₀ (sub_pos.mpr sep)]
  apply (step _ _).trans
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (sub_pos.mpr sep)]

/-- Only the high branch needs the lower comparison with the restarted
profile. The allowance h/4 covers the floor, cutoff or slope slack. -/
theorem agreement (sep : 2 * h < P) {g θ e : ℝ}
    (dichotomy : θ ≤ h / 4 ∨ θ = P)
    (upper : v ≤ g + e + h / 4) (lower : θ = P → g ≤ v + e + h / 4)
    (small : |g - θ| + e < h / 2) :
    truncate P h v = if θ = P then 1 else 0 := by
  split
  next hθ =>
    exact truncate_high sep (by linarith [lower hθ,neg_le_abs (g - θ),le_abs_self (g - θ)])
  next hθ =>
    exact truncate_low sep (by linarith [dichotomy.resolve_right hθ,le_abs_self (g - θ)])

variable {α : Type*} [MeasurableSpace α]

/-- On any retained measurable part of the board with the two comparisons,
the bad area times the threshold is bounded by twice the L¹ bill.
The estimate is simultaneous in the choice of the bad set. -/
theorem disagreement_area (μ : Measure α) (S : Set α) (ms : MeasurableSet S)
    (sep : 2 * h < P) (g θ v e : α → ℝ)
    (mg : Measurable g) (mθ : Measurable θ)
    (two : ∀ z ∈ S, θ z ≤ h / 4 ∨ θ z = P)
    (up : ∀ z ∈ S, v z ≤ g z + e z + h / 4)
    (lo : ∀ z ∈ S, θ z = P → g z ≤ v z + e z + h / 4)
    (bad : ∀ z ∈ S, truncate P h (v z) ≠ if θ z = P then 1 else 0) :
    ENNReal.ofReal (h / 2) * μ S ≤
      (∫⁻ z, ENNReal.ofReal |g z - θ z| ∂μ) + ∫⁻ z, ENNReal.ofReal (e z) ∂μ := by
  rw [← setLIntegral_const, ← lintegral_add_left
    (show Measurable (fun z => ENNReal.ofReal |g z - θ z|) from (mg.sub mθ).norm.ennreal_ofReal)]
  apply le_trans _ (setLIntegral_le_lintegral S _)
  apply setLIntegral_mono' ms
  intro z hz
  have b : h / 2 ≤ |g z - θ z| + e z :=
    le_of_not_gt fun small => bad z hz (agreement sep (two z hz) (up z hz) (lo z hz) small)
  exact (ENNReal.ofReal_le_ofReal b).trans ENNReal.ofReal_add_le

/-- U=x², E=x¹⁸, P of order x⁻⁶, Rw of order x³⁶.
Even a threshold as small as x⁻⁷ leaves nine powers to spare. -/
theorem agreement_scale {C ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (A : ℝ≥0∞) (h : ℝ), 1 / x ^ 7 ≤ h →
      ENNReal.ofReal (h / 2) * A ≤ ENNReal.ofReal (C * x ^ 20) →
      A ≤ ENNReal.ofReal (ε * x ^ 36) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (2 * C / ε)]
    with x one large
  intro A h hmin b
  have px : 0 < x := zero_lt_one.trans_le one
  have ph : 0 < h / 2 := half_pos (lt_of_lt_of_le (by positivity) hmin)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ph).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul ph.le]
  apply b.trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hmin (by norm_num : (0 : ℝ) ≤ 2)) (by positivity))
  have t := (div_le_iff₀ pe).mp (large.trans (le_self_pow₀ one (by decide : 9 ≠ 0)))
  field_simp
  linarith

end SquarePacking.WastedSpace.SharpWaste.Gap
