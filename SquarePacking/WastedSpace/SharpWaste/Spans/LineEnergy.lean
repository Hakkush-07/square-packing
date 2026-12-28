module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LineExcess
public import SquarePacking.WastedSpace.SharpWaste.Spans.MaskSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retained energy on the permitted band

Four bounds suffice pointwise. Away from the band a height is
charged to either the truncated moment, the excess above the first
cutoff, or the maximum times the size of the exceptional set.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {f g w : ℝ → ℝ} {L x a b T η ε σ : ℝ} {X : Set ℝ}

def band (f g : ℝ → ℝ) (x b ε η : ℝ) (X : Set ℝ) (L : ℝ := x ^ 30) :=
  (Icc (-2) (L + 2) \ X) ∩
    {t | η / x ^ 12 ≤ |f t| ∧ g t ≤ (b / 2 + ε) / x ^ 12}

variable (r : LineData f g w x a b T η ε σ (excessTolerance σ ε T) L)

include r in
theorem band_measurable (mx : MeasurableSet X) : MeasurableSet (band f g x b ε η X L) :=
  (measurableSet_Icc.diff mx).inter
    ((measurableSet_le measurable_const r.rate.cont.abs.measurable).inter
      (measurableSet_le r.cont.measurable measurable_const))

include r in
theorem band_split (px : 0 < x) (pe : 0 < ε) (t : ℝ) :
    ENNReal.ofReal (f t ^ 2) ≤
      (band f g x b ε η X L).indicator (fun z => ENNReal.ofReal (f z ^ 2)) t +
      (ENNReal.ofReal (min (g t) (η / x ^ 12) ^ 2) +
      (upperLoss g L x b T ε t + X.indicator (fun _ => ENNReal.ofReal ((T / x ^ 12) ^ 2)) t)) := by
  by_cases ht : t ∈ Icc (-2) (L + 2)
  · by_cases bad : t ∈ X
    · apply le_add_left
      apply le_add_left
      apply le_add_left
      rw [indicator_of_mem bad,← sq_abs]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (r.rate.max_bound t) 2)
    by_cases low : |f t| < η / x ^ 12
    · rw [← sq_abs (f t)]
      exact le_add_left (le_add_right (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (abs_nonneg _) (le_min (r.magnitude t) low.le) 2)))
    by_cases high : (b / 2 + ε) / x ^ 12 < g t
    · exact le_add_left (le_add_left (le_add_right (r.upper_point px pe ht high.le)))
    have inside : t ∈ band f g x b ε η X L := ⟨⟨ht,bad⟩,le_of_not_gt low,le_of_not_gt high⟩
    rw [indicator_of_mem inside]
    exact le_add_right le_rfl
  have out : t ≤ -1 ∨ L + 1 ≤ t := by
    by_contra! h
    exact ht ⟨by linarith,by linarith⟩
  rw [r.rate.outside t out,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero]
  exact zero_le

include r in
theorem band_energy (px : 0 < x) (pt : 0 < T) (ps : 0 < σ) (pe : 0 < ε)
    (mx : MeasurableSet X)
    (cost : ENNReal.ofReal ((T / x ^ 12) ^ 2) * volume X ≤ ENNReal.ofReal σ) :
    ENNReal.ofReal (2 * (1 - a) - 4 * σ) ≤
      ∫⁻ t in band f g x b ε η X L, ENNReal.ofReal (f t ^ 2) := by
  have mb := band_measurable r mx
  have me : Measurable ((band f g x b ε η X L).indicator
      (fun z => ENNReal.ofReal (f z ^ 2))) :=
    ((r.rate.cont.pow 2).measurable.ennreal_ofReal).indicator mb
  have ml : Measurable (fun t => ENNReal.ofReal (min (g t) (η / x ^ 12) ^ 2)) :=
    ((r.cont.min (continuous_const (y := η / x ^ 12))).pow 2).measurable.ennreal_ofReal
  have h := r.energy.trans (lintegral_mono (μ := volume) (band_split (X := X) r px pe))
  rw [lintegral_add_left me,lintegral_indicator mb,lintegral_add_left ml,
    lintegral_add_left (upperLoss_measurable r.cont),lintegral_indicator mx,
    setLIntegral_const] at h
  rw [show 2 * (1 - a) - 4 * σ = 2 * (1 - a) - σ - (σ + (σ + σ)) by ring,
    ENNReal.ofReal_sub _ (by positivity),tsub_le_iff_right,
    ENNReal.ofReal_add ps.le (by positivity),ENNReal.ofReal_add ps.le ps.le]
  exact h.trans (add_le_add le_rfl (add_le_add r.low (add_le_add (r.upper_cost px pt pe) cost)))

end SquarePacking.WastedSpace.SharpWaste.Spans
