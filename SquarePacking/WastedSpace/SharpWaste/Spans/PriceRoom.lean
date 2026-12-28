module

public import SquarePacking.WastedSpace.SharpWaste.Spans.CappedLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive space for further exclusions

The cap uses only half of the final slack. The remaining half absorbs
the floor and leaves a relative width independent of the stage index.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint

def fraction (M ε : ℝ) := ε / (16 * (M + ε))

theorem section_fraction {M ε : ℝ} (pm : 0 < M) (pe : 0 < ε) :
    0 < fraction M ε ∧ fraction M ε ≤ 1 / 16 := by
  unfold fraction
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem price_room {M ε b w x q ξ D Z V H : ℝ} (pm : 0 < M) (pe : 0 < ε)
    (px : 0 < x) (nb : 0 ≤ b) (bill : b / x ^ 18 ≤ 2 * M + ε)
    (waste : w ≤ M * x ^ 18) (nf : 0 ≤ ξ) (nd : 0 ≤ D)
    (fee : 2 * ξ * D * M ≤ ε / 8) (wide : M + ε < x ^ 5)
    (eq : q = fraction M ε) (miss : Z ≤ q * x ^ 30) (excess : V / H ≤ q * x ^ 30) :
    let a := (b / x ^ 18 / 2 + ε / 2) / x ^ 12
    0 < a ∧ a < 1 / x ^ 7 ∧
      q * x ^ 30 + Z + ((b / 2 + 2 * ξ * (D * w)) / a + V / H) < x ^ 30 := by
  intro a
  have pa : 0 < a := by unfold a; positivity
  have pq : 0 < q := eq.symm ▸ (section_fraction pm pe).1
  have cap : a ≤ (M + ε) / x ^ 12 :=
    div_le_div_of_nonneg_right (by linarith only [bill]) (by positivity)
  refine ⟨pa,cap.trans_lt ?_,?_⟩
  · field_simp
    exact wide
  have upper : 2 * ξ * (D * w) ≤ ε / 8 * x ^ 18 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right fee (by positivity : 0 ≤ x ^ 18))
    linarith only [mul_le_mul_of_nonneg_left waste (by positivity : 0 ≤ 2 * ξ * D)]
  have refund : q * x ^ 30 * a ≤ ε / 16 * x ^ 18 := by
    apply (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ q * x ^ 30)).trans_eq
    rw [eq,fraction]
    field_simp
  have coeff : x ^ 30 * a = b / 2 + ε / 2 * x ^ 18 := by
    unfold a
    field_simp
  have pay : (b / 2 + 2 * ξ * (D * w)) / a ≤ x ^ 30 - 4 * (q * x ^ 30) := by
    rw [div_le_iff₀ pa]
    linarith only [upper,refund,coeff,mul_pos pe (by positivity : 0 < x ^ 18)]
  linarith only [pay,excess,miss,mul_pos pq (by positivity : 0 < x ^ 30)]

theorem price_scale {M ε C V τ : ℝ} (pm : 0 < M) (pe : 0 < ε)
    (pc : 0 < C) (pv : 0 < V) (pt : 0 < τ) (Z : ℝ) :
    ∀ᶠ x : ℝ in atTop, M + ε < x ^ 5 ∧ Z * x ^ 23 ≤ fraction M ε * x ^ 30 ∧
    ∀ w ∈ Icc 0 (M * x ^ 18),
      ((2 * x ^ 2 + 2) * C * ((diskArea 200).toReal * w) + V * w ^ 2) /
        (τ * x ^ 12) ≤ fraction M ε * x ^ 30 := by
  let D := (diskArea 200).toReal
  let q := fraction M ε
  have pq : 0 < q := (section_fraction pm pe).1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).eventually (eventually_gt_atTop (M + ε)),
    (tendsto_pow_atTop (by decide : 7 ≠ 0)).eventually (eventually_ge_atTop (Z / q)),
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).eventually
      (eventually_ge_atTop ((4 * C * D * M + V * M ^ 2) / (q * τ)))]
      with x one wide miss budget
  have px := zero_lt_one.trans_le one
  refine ⟨wide,?_,?_⟩
  · have m := (div_le_iff₀ pq).mp miss
    change Z * x ^ 23 ≤ q * _
    linarith only [mul_le_mul_of_nonneg_right m (show 0 ≤ x ^ 23 by positivity)]
  intro w hw
  have dn : 0 ≤ D := ENNReal.toReal_nonneg
  have h := (div_le_iff₀ (mul_pos pq pt)).mp budget
  have a : (2 * x ^ 2 + 2) * C * (D * w) ≤ 4 * C * D * M * x ^ 36 := by
    calc
      _ ≤ 4 * x ^ 2 * C * (D * (M * x ^ 18)) := by
        have nw := hw.1
        gcongr
        · linarith [one_le_pow₀ one (n := 2)]
        exact hw.2
      _ = 4 * C * D * M * x ^ 20 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide)) (by positivity)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 hw.2 2) pv.le
  change (_ * C * (D * w) + _) / _ ≤ q * _
  rw [div_le_iff₀ (by positivity)]
  linarith only [a,b,mul_le_mul_of_nonneg_right h (show 0 ≤ x ^ 36 by positivity)]

end SquarePacking.WastedSpace.SharpWaste.Spans
