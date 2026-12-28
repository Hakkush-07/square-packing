module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BandMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Block coverage and the exceptional budgets in packing units -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {S a x η e σ ρ l u : ℝ} {g k m : ℕ}

theorem sample_loss_le (px : 0 < x) (small : k * e ≤ η) :
    sampleLoss g k e x (η * x ^ 24) (η * x ^ 24) ≤
      (21 * g + 20 : ℝ) * η * x ^ 24 := by
  have h := mul_le_mul_of_nonneg_right small (pow_nonneg px.le 24)
  unfold sampleLoss
  linarith only [h,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g)]

/-- Reserve a second exceptional length η x^24 for additional tests.
It is separate from the RunBand exception but has the same scale. -/
theorem mesh_coverage (pa : 0 < a) (ps : 0 < S) (px : 0 < x)
    (pg : 0 < g) (pk : 0 < k) (pm : 0 < m)
    (pr : 0 < ρ) (sr : ρ ≤ 1 / 100) (nh : 0 ≤ η)
    (span : |(u - l) / x ^ 24 - S| ≤ σ) (se : σ ≤ η)
    (small : k * e ≤ η) (thin : 4 * ((21 * g + 20 : ℝ) * η) ≤ ρ * S)
    (large : 3 * (g * (k / (m : ℝ))) / (ρ * S * a) ≤ x ^ 12) :
    CoverageScale (S * x ^ 24) l u (g * (k * (x ^ 12 / (m * a))))
      (sampleLoss g k e x (η * x ^ 24) (η * x ^ 24)) ρ := by
  have small' : η ≤ ρ * S := by
    linarith only [thin,nh,mul_nonneg (Nat.cast_nonneg g) nh]
  refine ⟨by positivity,by positivity,sr,?_,?_,?_⟩
  · rw [abs_le]
    obtain ⟨lo,hi⟩ := abs_le.mp (span.trans (se.trans small'))
    constructor
    · have b := (le_div_iff₀ (pow_pos px 24)).mp (le_sub_iff_add_le.mp lo)
      linarith only [b]
    have b := (div_le_iff₀ (pow_pos px 24)).mp (sub_le_iff_le_add.mp hi)
    linarith only [b]
  · have h := (div_le_iff₀ (by positivity)).mp large
    have p : 0 < (m : ℝ) := by positivity
    have j := (div_le_iff₀ p).mp (show 3 * (g : ℝ) * k / m ≤ x ^ 12 * (ρ * S * a) by
      rwa [mul_div_assoc,mul_assoc])
    field_simp
    linarith only [j]
  exact (mul_le_mul_of_nonneg_left (sample_loss_le (g := g) px small)
    (by norm_num : (0 : ℝ) ≤ 4)).trans
    (by linarith only [mul_le_mul_of_nonneg_right thin (pow_nonneg px.le 24)])

end SquarePacking.WastedSpace.SharpWaste.Gap
