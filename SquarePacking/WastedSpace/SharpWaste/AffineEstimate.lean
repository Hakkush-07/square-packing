module

public import SquarePacking.WastedSpace.SharpWaste.ConstantProfile
public import SquarePacking.WastedSpace.SharpWaste.AffineTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local affine phase and uniform traces

A fixed tolerance for the horizontal character and a lower bound on
the transverse frequency give one vertical affine model. Both errors
are proportional to the local waste at the center.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

universe u

/-- Appendix A, (A5) and (A6). The frequency threshold α is measured
in units of e. The model is valid on every horizontal section using
the background phase on tile edges. -/
theorem local_affine_estimate :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {M e α : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 → 0 < α → α ≤ 1 / 4 →
      boxWaste tile z (100 * M / e) ≤ η * α →
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      let frame := profileFrame tile z M e
      α * e ≤ |Real.sin frame.angle| →
      ∀ b : ℂ, e ^ 2 * (∫ p in box z (10 * M / e), ‖horizontalCharacter tile p - b‖) ≤ α * M ^ 2 →
      ∃ c : ℂ, ‖c‖ = 1 ∧
        let D := C * M ^ 2 * boxWaste tile z (100 * M / e) / α
        let err := affineError tile frame c
        (∀ y ∈ Icc (z.2 - M / e) (z.2 + M / e),
          ∀ I ⊆ Icc (z.1 - M / e) (z.1 + M / e), e * (∫ x in I, err (x, y)) ≤ 2 * D) ∧
        e ^ 2 * (∫ p in box z (M / e), err p) ≤ 4 * M * D := by
  obtain ⟨A, τ, ha, ht, pick⟩ := exists_constant_profile.{u}
  obtain ⟨B, ε, hb, hε, applyModel⟩ := affine_error_from_profile.{u}
  refine ⟨B + A, min τ ε, by positivity, by positivity, ?_⟩
  intro ι tile hd z M e α hm he he' hα hα' low i hi small frame freq b flat
  obtain ⟨c, unit, cost⟩ := pick tile hd z hm he he' hα hα'
    (low.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hα.le)) i hi small freq b flat
  refine ⟨c, unit, ?_⟩
  intro D err
  have le := low.trans ((mul_le_of_le_one_right (le_min ht.le hε.le)
    (by linarith : α ≤ 1)).trans (min_le_right ..))
  obtain ⟨traces, area⟩ := applyModel tile hd z hm he he' le i hi small c
  let K := boxWaste tile z (100 * M / e)
  have bound : B * M * K + profileDistance
      (scaledPhase (rotatedPhase tile frame .vertical) e) M c ≤ D := by
    rw [mul_assoc]
    apply (add_le_add (mul_le_mul_of_nonneg_left (first_moment_scale hm hα hα'
      (show 0 ≤ K from boxWaste_nonneg ..)) hb.le) cost).trans_eq
    unfold D K
    ring
  have hM : 0 < M := by linarith
  exact ⟨fun y hy I hI => (traces y hy I hI).trans
    (mul_le_mul_of_nonneg_left bound (by norm_num)),
    area.trans (mul_le_mul_of_nonneg_left bound (by positivity))⟩

end SquarePacking.WastedSpace.SharpWaste
