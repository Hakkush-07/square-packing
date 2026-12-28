module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Restoration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The low velocity on a whole band
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter ThreeAngles

open Classical in
/-- The low-velocity estimate with the erased neighborhood restored.
The only allocation hypotheses refer to Z, the part away from high
tiles. No assumption on the contact keys is made on Y. -/
theorem low_direction {ε : ℝ} (pe : 0 < ε) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    ∀ {α : Type*} {n : ℕ} {L η δ u R t P σ r : ℝ} (Q : Packing (Fin n) L L), 0 ≤ L →
    ∀ (W : Windows α) (D G : Family Q.pinwheelCompletion η),
    (∀ k ∈ D.keys, ∃ i t, SlabUse W Q.pinwheelCompletion k i t) →
    (∀ k ∈ G.keys, SmoothUse W Q.pinwheelCompletion k) →
    0 ≤ u → (∀ k ∈ G.keys, u ≤ G.width k) →
    0 < η → 384 * η ≤ ρ → 0 < δ → δ ≤ Real.pi / 8 → δ ≤ ρ * η →
    2 * Q.waste - (2 * D.total + u ^ 2 * G.jumps δ) ≤ ε / 2 * Q.waste * ρ ^ 2 →
    0 ≤ t → t < P → 0 < σ → 2 * t ≤ σ → σ ≤ P → 1 ≤ r → P ≤ η / 64 →
    SingleHigh Q.pinwheelCompletion δ t P →
    ∀ (d : TransportDirection) (Y Z : Set Point), MeasurableSet Y → MeasurableSet Z →
    (∀ z ∈ Z, ‖z‖ ≤ R) →
    (∀ z ∈ Y, ∃ j, (Q.pinwheelCompletion j).inclination = P ∧
      (disk (d.physical z) r ∩ (Q.pinwheelCompletion j).closedTile).Nonempty) →
    (∀ z ∈ Z, ∀ i, (disk (d.physical z) 1 ∩ (Q.pinwheelCompletion i).openTile).Nonempty →
      (Q.pinwheelCompletion i).inclination ≠ P) →
    (∀ k ∈ D.keys ∪ G.keys, ¬ SmoothUse (testWindows d Z) Q.pinwheelCompletion k) →
    velocityMass Q.pinwheelCompletion (slopeWeight σ) d (Y ∪ Z) ≤
      ENNReal.ofReal (C * σ / (P - t)) * (diskArea (r + 10) * ENNReal.ofReal Q.waste) +
      ENNReal.ofReal (ε * Q.waste) := by
  obtain ⟨ρ,pr,far⟩ := unused_direction pe
  obtain ⟨C,pc,restore⟩ := restore_near_high
  refine ⟨ρ,C,pr,pc,?_⟩
  intro α n L η δ u R t P σ r Q hl W D G slabs smooth pu long ph sh pd hs sd gap
    nt ltP ps low high big cap single d Y Z my mz bd near miss out
  have ht : ∀ i, (Q.pinwheelCompletion i).inclination ≤ η / 64 := by
    intro i
    have a : (Q.pinwheelCompletion i).inclination ≤ P :=
      (single.2.2 i).elim (fun l => l.trans ltP.le) Eq.le
    -- It is enough that the actual high tilt is small relative to the trim.
    exact a.trans cap
  have small := far Q hl W D G slabs smooth pu long ph sh pd hs sd gap
    (slopeWeight σ) d Z mz bd (fun z hz i hi =>
      low_slope ps (high.trans single.1) hs
        (((single.2.2 i).resolve_right (miss z hz i hi)).trans (by linarith))) ht out
  exact (lintegral_union_le ..).trans (add_le_add
    (restore Q hl pd hs nt ltP ps high big single d Y my near) small)

end SquarePacking.WastedSpace.SharpWaste.Gap
