module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the tolerances in order
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter

/-- Fix the energy tolerance first. The bound on the trace is
chosen independently of the width and approximation tolerances. -/
theorem accuracy {a ε r : ℝ} (pa : 0 < a) (pe : 0 < ε) (hu : r < 1) :
    ∃ v > (0 : ℝ), 6 * v < 2 * (1 - r) ∧ 6 * v ≤ ε ∧ 6 * v ≤ ε * a ^ 2 ∧
    ∀ T > (0 : ℝ), ∃ u τ : ℝ, 0 < u ∧ 0 < τ ∧ 36 * u ≤ a ∧
      u * (2 * a / 3) * Real.sqrt (2 * a) < 8 * v ∧
      36 * u * (T + a) ≤ v * a ^ 2 ∧ (2 * penalty a T u + T + 1) * τ ≤ v := by
  obtain ⟨v,pv,hv⟩ := exists_between (lt_min (show 0 < (1 - r) / 3 by linarith)
    (lt_min (show 0 < ε / 6 by positivity) (show 0 < ε * a ^ 2 / 6 by positivity)))
  obtain ⟨a₁,a₂⟩ := lt_min_iff.mp hv
  obtain ⟨a₂,a₃⟩ := lt_min_iff.mp a₂
  refine ⟨v,pv,by linarith,by linarith,by linarith,?_⟩
  intro T pt
  obtain ⟨u,pu,h⟩ := exists_between (lt_min (show 0 < a / 36 by positivity)
    (lt_min (show 0 < 8 * v / (2 * a / 3 * Real.sqrt (2 * a)) by positivity)
      (show 0 < v * a ^ 2 / (36 * (T + a)) by positivity)))
  obtain ⟨b₁,b₂⟩ := lt_min_iff.mp h
  obtain ⟨b₂,b₃⟩ := lt_min_iff.mp b₂
  have pc := penalty_pos pa pt pu
  have cost : 0 < 2 * penalty a T u + T + 1 := by positivity
  refine ⟨u,v / (2 * penalty a T u + T + 1),pu,by positivity,by linarith,?_,?_,?_⟩
  · rw [mul_assoc]
    exact (lt_div_iff₀ (by positivity)).mp b₂
  · linarith only [(lt_div_iff₀ (by positivity)).mp b₃]
  exact (mul_div_cancel₀ _ cost.ne').le

end SquarePacking.WastedSpace.SharpWaste.Typical
