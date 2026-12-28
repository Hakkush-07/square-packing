module

public import SquarePacking.WastedSpace.FourAngles.Drift
import Mathlib.Tactic.Linarith

/-! # The number of ordinary pairs and the size of the overshoot -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable (f : Frame)

theorem before_last :
    4 * ((firstReset f : ℝ) - 1) * f.p < eta f := by
  have h : 1 ≤ firstReset f := firstReset_pos f
  have k : firstReset f - 1 < firstReset f := by omega
  have a := (drift_lower f _ (fun _ hi => before_reset f (hi.trans k))).trans_lt
    (before_reset f k)
  rwa [Nat.cast_sub h, Nat.cast_one] at a

/-- This form controls both the ordinary charge and the relative size of a reset. -/
theorem reset_scale :
    (firstReset f : ℝ) * f.p ∈ Icc (eta f / 5) (eta f / 3) := by
  constructor
  · linarith only [firstReset_hit f, drift_le f (firstReset f)]
  · linarith only [before_last f, p_le_eta f, f.pp]

/-- The first crossing takes η/(4p) pairs up to less than one pair. -/
theorem firstReset_error :
    |(firstReset f : ℝ) - eta f / (4 * f.p)| < 1 := by
  have p : 0 < 4 * f.p := by linarith [f.pp]
  have b : (firstReset f : ℝ) * f.p < 2 := by linarith [(reset_scale f).2, eta_le f]
  rw [abs_lt]
  constructor
  · suffices eta f / (4 * f.p) < (firstReset f : ℝ) + 1 by linarith
    apply (div_lt_iff₀ p).mpr
    linarith only [drift_upper f (firstReset f), firstReset_hit f,
      mul_lt_mul_of_pos_right b f.pp]
  · suffices (firstReset f : ℝ) - 1 < eta f / (4 * f.p) by linarith
    apply (lt_div_iff₀ p).mpr
    linarith only [before_last f]

theorem overshoot :
    drift f (firstReset f) ∈ Ico (eta f) (eta f + 4 * f.p + 2 * f.p ^ 2) := by
  refine ⟨firstReset_hit f, ?_⟩
  have pos := firstReset_pos f
  have k : firstReset f - 1 < firstReset f := by omega
  have step := drift_step f (firstReset f - 1)
  rw [Nat.sub_add_cancel pos] at step
  linarith only [step,before_reset f k]

theorem drift_at_reset :
    drift f (firstReset f) ∈ Icc (eta f) (eta f + 5 * f.p) := by
  obtain ⟨a,b⟩ := overshoot f
  exact ⟨a, by linarith only [b, Layer.p_sq f, f.t_le, f.ht]⟩

theorem reset_drift_small : drift f (firstReset f) ≤ 2 * eta f := by
  linarith only [(drift_at_reset f).2, p_le_eta f, f.pp]

end SquarePacking.WastedSpace.FourAngles
