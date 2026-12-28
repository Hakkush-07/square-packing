module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PairEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed phase comparison before removing wraps

The sign of the initial shift changes on the other span. With
positive interval lengths both spans have the same target p |u|.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

def directed (right : Bool) (p : ℝ) := if right then p else -p

def stepSize (d : TransportDirection) (right : Bool) (p : ℝ) :=
  orient d (-directed right p)

theorem step_abs (d : TransportDirection) (right : Bool) {p : ℝ} (pp : 0 < p) :
    |stepSize d right p| = p := by
  cases d <;> cases right <;> simp [stepSize,orient,directed,abs_of_pos pp]

theorem step_target (d : TransportDirection) (right : Bool) (p : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    let t := signShift u (stepSize d right p) z
    (-orient d (t - z)) * u z = directed right (p * |u z|) := by
  rcases le_or_gt 0 (u z) with pos|neg
  · cases d <;> cases right <;> simp [stepSize,orient,directed,signShift,pos,abs_of_nonneg pos]
  cases d <;> cases right <;>
    simp [stepSize,orient,directed,signShift,not_le.mpr neg,abs_of_neg neg]

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}

theorem PathData.jump (data : PathData f u cost S G x y a p σ H)
    (line : SampleLine u g w S x a b T η ε σ L (L / x ^ 9))
    (trace : u = traceLine P.pinwheelCompletion δ (across d) y)
    (inc : Increments P.pinwheelCompletion δ (across d) y p x S)
    (buffer : 2 * x ^ 12 ≤ L / x ^ 9) (pp : 0 < p) (sp : p ≤ x ^ 12)
    (hy : y ∈ Icc s r) (right : Bool) (hr : remote L right ∈ Icc s r)
    {z : ℝ} (hz : z ∈ G) :
    let t := signShift u (stepSize (across d) right p) z
    let gain := phaseGain f.flow y (remote L right)
    4 * integerDistance (gain t - gain z - directed right (p * |u z|)) ≤
      4 * H + 1 / x ^ 2 := by
  intro t gain
  have step : |t - z| = p := (signShift_step ..).trans (step_abs _ _ pp)
  have off : t - z ∈ ({p,-p} : Set ℝ) := by
    rcases le_total 0 (t - z) with m|m
    · rw [abs_of_nonneg m] at step
      exact .inl step
    rw [abs_of_nonpos m] at step
    exact .inr (show t - z ∈ ({-p} : Set ℝ) from mem_singleton_iff.mpr (by linarith))
  have h := inc z (data.subset hz) (t - z) off
  rw [crossError,show z + (t - z) = t by ring,phase_section_cross,phase_section_cross,across_twice,
    ← trace,show -(orient (across d) (t - z)) * u z = directed right (p * |u z|) from
      step_target _ _ _ _ _] at h
  have h₁ := data.phase hy hr (data.members hz (.inr rfl)).1
  have h₂ := data.phase hy hr (data.members hz (.inl step)).1
  dsimp only at h₁ h₂
  have end₁ := data.at_end line buffer sp hz (by simpa using pp.le : |z-z| ≤ p) right
  have end₂ := data.at_end line buffer sp hz step.le right
  dsimp only at end₁ end₂
  rw [end₁] at h₁
  rw [end₂] at h₂
  exact phase_pair (by split <;> simp) h₁ h₂ h

end SquarePacking.WastedSpace.SharpWaste.Spans
