module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated residual estimate for the transported velocities
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

open Classical in
/-- Integrated unused-direction test for a bounded measurable set of
sections. No hypothesis about the opposite normal or about the length
of a missing flight is required. The order of selection is important.
The test width is chosen before demanding sufficiently small slack. -/
theorem unused_direction {ε : ℝ} (pe : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ {α : Type*} {n : ℕ} {L η δ u R : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ (W : Windows α) (D G : Family P.pinwheelCompletion η),
    (∀ k ∈ D.keys, ∃ i t, SlabUse W P.pinwheelCompletion k i t) →
    (∀ k ∈ G.keys, SmoothUse W P.pinwheelCompletion k) →
    0 ≤ u → (∀ k ∈ G.keys, u ≤ G.width k) →
    0 < η → 384 * η ≤ ρ → 0 < δ → δ ≤ Real.pi / 8 → δ ≤ ρ * η →
    2 * P.waste - (2 * D.total + u ^ 2 * G.jumps δ) ≤ ε / 2 * P.waste * ρ ^ 2 →
    ∀ (g : UnitSquare → ℝ) (d : TransportDirection) (Z : Set Point),
    MeasurableSet Z → (∀ p ∈ Z, ‖p‖ ≤ R) →
    (∀ p ∈ Z, ∀ i, (disk (d.physical p) 1 ∩ (P.pinwheelCompletion i).openTile).Nonempty →
      g (P.pinwheelCompletion i) = Real.tan (signedCap δ (P.pinwheelCompletion i))) →
    (∀ i, (P.pinwheelCompletion i).inclination ≤ η / 64) →
    (∀ k ∈ D.keys ∪ G.keys, ¬ SmoothUse (testWindows d Z) P.pinwheelCompletion k) →
    velocityMass P.pinwheelCompletion g d Z ≤ ENNReal.ofReal (ε * P.waste) := by
  obtain ⟨A,M,pa,pm,residual⟩ := residual_bound
  obtain ⟨C,pc,compare⟩ := normal_comparison
  obtain ⟨ρ,pr,sr,cut⟩ := test_width pa pm pc pe
  refine ⟨ρ,pr,?_⟩
  intro α n L η δ u R P hl W D G slabs smooth pu long ph sh pd hs sd gap g d Z mz bd agree tilt out
  have acc : Accuracy 1 ρ η 0 :=
    ⟨zero_lt_one,le_rfl,pr,sr,ph,by linarith,le_rfl,by norm_num⟩
  have b := residual P hl W D G slabs smooth pu long acc pd hs d Z mz bd
    (fun _ _ _ _ i _ => tilt i) out
  have nw := P.waste_nonneg hl hl
  have err := mul_le_mul_of_nonneg_right (cut ph sh pd sd) nw
  have a := (div_le_iff₀ (by positivity : 0 < ρ ^ 2)).mpr gap
  have bound := (compare P hl pd hs g d Z mz agree).trans (add_le_add b le_rfl)
  apply bound.trans
  have nn := localLoss_nn pa.le pm.le (le_refl 0) pr ph pd
  apply le_trans (b := ENNReal.ofReal (ε / 2 * P.waste +
    localLoss A M 0 ρ η δ * ((diskArea 10).toReal * P.waste)) +
    ENNReal.ofReal (δ ^ 2 * C * ((diskArea 10).toReal * P.waste)))
  · exact add_le_add (ENNReal.ofReal_le_ofReal (add_le_add a le_rfl)) le_rfl
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [err]

/-- The full field meets the tangent hypothesis on every test set. -/
theorem full_slope {δ : ℝ} (pd : 0 < δ) (hs : δ ≤ Real.pi / 8) {q : UnitSquare}
    (small : q.inclination ≤ δ / 2) :
    slopeWeight δ q = Real.tan (signedCap δ q) := by
  rw [slopeWeight_eq pd hs small,signedCap_eq hs (by linarith)]

/-- A second, lower cutoff deletes the high orientation exactly. -/
theorem low_slope {δ σ : ℝ} (ps : 0 < σ) (sub : σ ≤ δ) (hs : δ ≤ Real.pi / 8)
    {q : UnitSquare} (low : q.inclination ≤ σ / 2) :
    slopeWeight σ q = Real.tan (signedCap δ q) := by
  rw [slopeWeight_eq ps (sub.trans hs) low,signedCap_eq hs (by linarith)]

end SquarePacking.WastedSpace.SharpWaste.Gap
