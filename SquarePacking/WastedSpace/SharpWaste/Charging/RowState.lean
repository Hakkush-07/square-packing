module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An invariant for two staggered rows

The reference spacing alternates between p and 1-p. Measure
both heights from the original interface throughout the run.
A single increasing function pays for all three errors.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y : ι → ℝ} {i j k : ι} {t p ρ σ b c : ℝ}

structure RowState (X Y : ι → ℝ) (i j : ι) (t p ρ σ b : ℝ) : Prop where
  sign : |σ| = 1
  spacing : p ∈ Icc ρ (1 - ρ)
  offset : |X j - X i - p| ≤ b
  first : |Y i - (t - σ / 2)| ≤ b
  second : |Y j - (t + σ / 2)| ≤ b

theorem RowState.step (S : RowState X Y i j t p ρ σ b)
    (fee : stepError X Y σ i j k ≤ c - b) : RowState X Y j k t (1 - p) ρ (-σ) c := by
  have x : |X k - X i - 1| ≤ c - b := (le_add_of_nonneg_right (abs_nonneg _)).trans fee
  have y : |Y j - Y k - σ| ≤ c - b := (le_add_of_nonneg_left (abs_nonneg _)).trans fee
  have bc := sub_nonneg.mp ((abs_nonneg _).trans x)
  refine ⟨(abs_neg σ).trans S.sign, ⟨by linarith [S.spacing.2], by linarith [S.spacing.1]⟩,
    ?_, ?_, ?_⟩
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp S.offset, abs_le.mp x]
  · rw [show t - -σ / 2 = t + σ / 2 by ring]
    exact S.second.trans bc
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp S.second, abs_le.mp y]

theorem RowState.safe (S : RowState X Y i j t p ρ σ b) (sr : ρ ≤ 1 / 10)
    (small : b ≤ ρ / 2) :
    X j - X i ∈ Icc (ρ / 2) (1 - ρ / 2) ∧
    σ * (Y j - Y i) ∈ Icc (3 / 4) (5 / 4) ∧ |Y i - t| ≤ 1 ∧ |Y j - t| ≤ 1 := by
  have dx := abs_le.mp S.offset
  obtain ⟨u, v⟩ := S.spacing
  have a := abs_le.mp S.first
  have d := abs_le.mp S.second
  refine ⟨⟨by linarith, by linarith⟩, ?_, abs_le.mpr ?_, abs_le.mpr ?_⟩
  all_goals
    rcases eq_or_eq_neg_of_abs_eq S.sign with rfl | rfl <;> constructor <;> linarith

/-- A coarse seed can be centered at the midpoint of its two
centers. Only the error of its normal spacing enters the initial cost. -/
theorem initial_state (sign : |σ| = 1) (off : X j - X i ∈ Icc ρ (1 - ρ))
    (vertical : |Y j - Y i - σ| ≤ 2 * b) (nb : 0 ≤ b) :
    RowState X Y i j ((Y i + Y j) / 2) (X j - X i) ρ σ b := by
  refine ⟨sign, off, by simpa using nb, abs_le.mpr ?_, abs_le.mpr ?_⟩ <;>
    constructor <;> linarith only [abs_le.mp vertical]

structure Strip (X Y : ι → ℝ) (a r t ρ B : ℝ) (Φ : ℝ → ℝ) : Prop where
  pos : 0 < ρ
  narrow : ρ ≤ 1 / 10
  small : B ≤ ρ / 2
  bound : ∀ x ∈ Icc a (r + 1), Φ x ≤ B
  advance : ∀ i j p σ, X i ∈ Ico a r → RowState X Y i j t p ρ σ (Φ (X i)) →
    ∃ k, stepError X Y σ i j k ≤ Φ (X j) - Φ (X i)

end SquarePacking.WastedSpace.SharpWaste.Charging
