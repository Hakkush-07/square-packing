module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation on a region of high occupation -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}
    {p q S σ η : ℝ}

private theorem deviation_off {V E : Set Point} {c b : ℝ} {F : Point → ℝ}
    (mv : MeasurableSet V) (me : MeasurableSet E) (range : ∀ z, F z ∈ Icc 0 c)
    (ref : b ∈ Icc 0 c) (agree : ∀ z ∈ V, z ∉ E → F z = b) :
    (∫⁻ z in V, ENNReal.ofReal |F z - b|) ≤ ENNReal.ofReal c * volume E := by
  rw [← setLIntegral_const,← lintegral_indicator me]
  apply le_trans _ (setLIntegral_le_lintegral V _)
  apply setLIntegral_mono' mv
  intro z hz
  by_cases bad : z ∈ E
  · rw [indicator_of_mem bad]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr (by
      obtain ⟨_,_⟩ := range z
      constructor <;> linarith [ref.1,ref.2]))
  simp [agree z hz bad]

private theorem trunc_range {p c : ℝ} (sep : 2 * c < p) (t : ℝ) :
    (p - 2 * c) * truncate p c t ∈ Icc 0 (p - 2 * c) := by
  have nn := sub_nonneg.mpr sep.le
  exact ⟨mul_nonneg nn (le_min zero_le_one (le_max_left ..)),
    mul_le_of_le_one_right nn (min_le_left ..)⟩

/-- A horizontal high reading fixes all four reference values. Each pair
can deviate only on the exceptional area, with amplitude at most p − 2c. -/
theorem high_deviation {E V : Set Point} {w : ℝ} (me : MeasurableSet E)
    (sep : 2 * (q * (1 / x ^ 6)) < p)
    (agree : ∀ z ∈ Metric.cthickening w (marginRegion x V), z ∉ E →
      Agreement f R false p (q * (1 / x ^ 6)) (1 / x ^ 7) z.swap p) (j : Bool) :
    let c := p - 2 * (q * (1 / x ^ 6))
    deviation f R j p q w V (if j then 0 else c) (if j then c else 0) ≤
      ENNReal.ofReal (2 * c) * volume E := by
  intro c
  have nc : 0 ≤ c := sub_nonneg.mpr sep.le
  have mv : MeasurableSet (Metric.cthickening w (marginRegion x V)) :=
    Metric.isClosed_cthickening.measurableSet
  have ends : (0 : ℝ) ∈ Icc 0 c ∧ c ∈ Icc 0 c := ⟨⟨le_rfl,nc⟩,nc,le_rfl⟩
  rw [two_mul, ENNReal.ofReal_add nc nc,add_mul]
  unfold deviation
  apply add_le_add
  · apply deviation_off mv me (fun z => trunc_range sep _) (by split <;> tauto)
    intro z hz out
    obtain ⟨lo,_,_,hi⟩ := agree z hz out
    cases j
    · change c * truncate p _ (longReading f R false _ z.swap) = c
      rw [lo,ite_eq_left rfl,mul_one]
    change c * truncate p _ (longReading f R (!false) _ z.swap.swap) = 0
    rw [hi rfl,mul_zero]
  apply deviation_off mv me (fun z => trunc_range sep _) (by split <;> tauto)
  intro z hz out
  obtain ⟨_,hi,lo,_⟩ := agree z hz out
  cases j
  · change c * truncate p _ (rowSignal f R false z.swap.2 z.swap.1) = 0
    rw [lo,mul_zero]
  change c * truncate p _ (rowSignal f R (!false) z.swap.1 z.swap.2) = c
  rw [hi,ite_eq_left rfl,mul_one]

end SquarePacking.WastedSpace.SharpWaste.Gap
