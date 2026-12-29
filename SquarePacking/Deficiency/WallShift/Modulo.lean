module

public import SquarePacking.Deficiency.WallShift.Phase
public import SquarePacking.WastedSpace.SharpWaste.Spans.PairPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sign of the real phase gain

A ratio close to the character of −Q and a phase step of −p force
the gain difference to be close to positive p modulo the integers. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallShift

open WastedSpace.SharpWaste

open Spans

variable {ζ : ℝ → ℂ} {Q : ℝ → ℝ} {a b u s p d h lam : ℝ} {S : Set ℝ}

theorem modulo_point {v : ℝ} (first : ‖ζ v - gridPhase (-Q v)‖ ≤ 2 * u)
    (second : ‖ζ (v + h) - gridPhase (-Q (v + h))‖ ≤ 2 * u) (p : ℝ) :
    4 * integerDistance (Q (v + h) - Q v - p) ≤
      4 * u + ‖ζ (v + h) - ζ v * gridPhase (-p)‖ := by
  have step : ‖ζ v - ζ (v + h) * gridPhase p‖ ≤ ‖ζ (v + h) - ζ v * gridPhase (-p)‖ := by
    rw [← mul_one ‖ζ (v + h) - _‖, ← norm_gridPhase p, ← norm_mul, sub_mul,
      mul_assoc (ζ v), ← gridPhase_add, neg_add_cancel, gridPhase_zero, mul_one, norm_sub_rev]
  have r := phase_pair (A := ζ (v + h)) (B := ζ v) (u := -Q (v + h)) (v := -Q v)
    (H := u) (norm_one : ‖(1 : ℂ)‖ = 1) (by simpa using second) (by simpa using first) step
  rwa [neg_sub_neg] at r

theorem modulo_shift (m : Measurable ζ) (unit : ∀ x, ‖ζ x‖ ≤ 1) (pu : 0 ≤ u)
    (pd : 0 < d) (step : |h| = lam / d) (small : lam < 2) (target : s * h = p)
    (ms : MeasurableSet S) (sub : S ⊆ Icc a b)
    (first : ∀ v ∈ S, ‖ζ v - gridPhase (-Q v)‖ ≤ 2 * u)
    (second : ∀ v ∈ S, ‖ζ (v + h) - gridPhase (-Q (v + h))‖ ≤ 2 * u) :
    (∫⁻ v in S, ENNReal.ofReal (4 * integerDistance (Q (v + h) - Q v - p))) ≤
      ENNReal.ofReal (4 * u) * volume S +
        (ENNReal.ofReal (4 / (2 - lam)) * (∫⁻ t in Icc a b, meanDeviation ζ s d t) +
          ENNReal.ofReal (4 / d)) := by
  have cost := fixed_shift m unit a b pd step small target
  have point (v : ℝ) (hv : v ∈ S) :
      ENNReal.ofReal (4 * integerDistance (Q (v + h) - Q v - p)) ≤
        ENNReal.ofReal (4 * u) + difference ζ p h v := by
    rw [difference, ← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (modulo_point (first v hv) (second v hv) p)
  apply (setLIntegral_mono' ms point).trans
  rw [lintegral_add_left measurable_const, setLIntegral_const]
  exact add_le_add le_rfl ((lintegral_mono_set sub).trans cost)

end SquarePacking.Deficiency.WallShift
