module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ThinLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the peak cutoff before the displacement

At bounded waste the cost from large peaks is proportional to the
reciprocal cutoff. The spacing test and the uncovered width cost
vanishing fractions independently of the displacement.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter

def peakCut (A T σ : ℝ) := 6 * T ^ 2 * A / σ

theorem peak_cut_pos {A T σ : ℝ} (pa : 0 < A) (pt : 0 < T) (ps : 0 < σ) :
    0 < peakCut A T σ := by unfold peakCut; positivity

theorem path_scale {A T σ Z : ℝ} (pa : 0 < A) (pt : 0 < T) (ps : 0 < σ) :
    ∀ᶠ x : ℝ in atTop, ∀ p > (0 : ℝ),
      let H := peakCut A T σ / x ^ 6
      H ≤ 1 / x ^ 2 / 2 ∧ 0 < p / x ∧ p / x ≤ p ∧
      (T / x ^ 12) ^ 2 * (3 * lostWidth (A * x ^ 18) H (p / x) p (Z * x ^ 23)) ≤ σ := by
  let K := peakCut A T σ
  have pk : 0 < K := peak_cut_pos pa pt ps
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (2 * K),
    eventually_ge_atTop (6 * T ^ 2 * (5 * A + Z) / σ)] with x one big huge
  have px := zero_lt_one.trans_le one
  intro p pp H
  refine ⟨?_,by positivity,div_le_self pp.le one,?_⟩
  · change K / x ^ 6 ≤ _
    field_simp
    linarith only [big,le_self_pow₀ one (by decide : 4 ≠ 0)]
  have high : A * x ^ 18 / H = σ * x ^ 24 / (6 * T ^ 2) := by
    unfold H peakCut
    field_simp
  have err : (2 * (2 * p) * (A * x ^ 18) / (p / x) + A * x ^ 18 + Z * x ^ 23) ≤
      σ * x ^ 24 / (6 * T ^ 2) := by
    calc
      _ = 4 * A * x ^ 19 + A * x ^ 18 + Z * x ^ 23 := by field_simp; ring
      _ ≤ 4 * A * x ^ 23 + A * x ^ 23 + Z * x ^ 23 := by
        gcongr <;> decide
      _ = (5 * A + Z) * x ^ 23 := by ring
      _ ≤ (x * σ / (6 * T ^ 2)) * x ^ 23 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [le_div_iff₀ (by positivity)]
        linarith only [(div_le_iff₀ ps).mp huge]
      _ = _ := by field_simp
  have cost : lostWidth (A * x ^ 18) H (p / x) p (Z * x ^ 23) ≤
      2 * (σ * x ^ 24 / (6 * T ^ 2)) := by
    unfold lostWidth
    linarith only [high,err]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cost
    (by norm_num : (0 : ℝ) ≤ 3)) (sq_nonneg (T / x ^ 12))).trans
  field_simp
  norm_num

end SquarePacking.WastedSpace.SharpWaste.Spans
