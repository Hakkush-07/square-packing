module

public import SquarePacking.Deficiency.LocalEstimates.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the section errors

The four costs are the excluded lines, the phase residual on the observed
section, the transverse displacement of the signed field and the error in
approximating the secant by a quadratic.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

/-- An integrable majorant for both endpoint comparisons. -/
def totalError (μ : ℝ) (U : Set ℝ) (a b c : ℝ → ℝ≥0∞) (x : ℝ) :=
  U.indicator (fun _ => ENNReal.ofReal 2) x + (a x + ENNReal.ofReal (2 * Real.pi) *
    (ENNReal.ofReal (4 * μ) * b x + ENNReal.ofReal (μ ^ 2) * c x))

theorem total_error_bound {U : Set ℝ} {a b c : ℝ → ℝ≥0∞} {μ E N A B C : ℝ}
    (pm : 0 < μ) (sm : μ ≤ 1) (pe : 0 < E) (pn : 0 < N) (pa : 0 < A)
    (pb : 0 < B) (pc : 0 < C) (mu : MeasurableSet U) (ma : Measurable a)
    (mb : Measurable b) (mc : Measurable c)
    (vu : volume U ≤ ENNReal.ofReal (N * E / μ))
    (va : (∫⁻ x, a x) ≤ ENNReal.ofReal (A * E / μ))
    (vb : (∫⁻ x, b x) ≤ ENNReal.ofReal (B * E ^ 2))
    (vc : (∫⁻ x, c x) ≤ ENNReal.ofReal (C * E ^ 2)) :
    Measurable (totalError μ U a b c) ∧
    (∫⁻ x, totalError μ U a b c x) ≤
      ENNReal.ofReal ((2 * N + A + 2 * Real.pi * (4 * B + C)) * (E / μ + μ * E ^ 2)) := by
  have mi : Measurable (U.indicator (fun _ => ENNReal.ofReal 2)) :=
    measurable_const.indicator mu
  have mf : Measurable (fun x => ENNReal.ofReal (4 * μ) * b x) := measurable_const.mul mb
  refine ⟨mi.add (ma.add (measurable_const.mul (mf.add (measurable_const.mul mc)))), ?_⟩
  unfold totalError
  rw [lintegral_add_left mi, lintegral_indicator mu, setLIntegral_const,
    lintegral_add_left ma, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left mf, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (add_le_add (mul_le_mul_right vu _) (add_le_add va (mul_le_mul_right
    (add_le_add (mul_le_mul_right vb _) (mul_le_mul_right vc _)) _))).trans
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * μ),
    ← ENNReal.ofReal_mul (sq_nonneg μ),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have small : μ ^ 2 ≤ μ := by nlinarith
  have h := mul_le_mul_of_nonneg_right small
    (show 0 ≤ 2 * Real.pi * (C * E ^ 2) by positivity)
  rw [mul_div_assoc N, mul_div_assoc A]
  linarith only [h, show 0 ≤ (2 * N + A) * (μ * E ^ 2) by positivity,
    show 0 ≤ 2 * Real.pi * (4 * B + C) * (E / μ) by positivity]

/-- Leave enough room for the trajectory to hit both exterior sections
over the board. Each margin has width twice the full travel allowance. -/
theorem end_margins {N K L E μ : ℝ} {U : Set ℝ}
    (pn : 0 < N) (pk : 0 < K) (pe : 0 < E) (pm : 0 < μ) (sm : μ ≤ 1)
    (mu : MeasurableSet U) (price : volume U ≤ ENNReal.ofReal (N * E / μ)) :
    ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal ((N + 4 * K) * E / μ) ∧
      ∀ x ∈ Icc 0 L, x ∉ V → x ∉ U ∧ ∀ z, |z - x| ≤ 2 * (K * E) → z ∈ Icc 0 L := by
  let r := 2 * (K * E)
  have pr : 0 < r := by unfold r; positivity
  refine ⟨U ∪ (Icc 0 r ∪ Icc (L - r) L), mu.union (measurableSet_Icc.union measurableSet_Icc),
    ?_, ?_⟩
  · apply (measure_union_le ..).trans
    apply (add_le_add price (measure_union_le ..)).trans
    rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel,
      ← ENNReal.ofReal_add pr.le pr.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [add_mul, add_div]
    apply add_le_add le_rfl
    exact (show r + r = 4 * K * E by unfold r; ring).trans_le
      (le_div_self (by positivity) pm sm)
  intro x hx out
  refine ⟨fun h => out (Or.inl h), ?_⟩
  have lo : r ≤ x := le_of_not_ge fun h => out (Or.inr (Or.inl ⟨hx.1, h⟩))
  have hi : x ≤ L - r := le_of_not_ge fun h => out (Or.inr (Or.inr ⟨h, hx.2⟩))
  intro z hz
  change |z - x| ≤ r at hz
  exact ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩

end SquarePacking.Deficiency.LocalEstimates
