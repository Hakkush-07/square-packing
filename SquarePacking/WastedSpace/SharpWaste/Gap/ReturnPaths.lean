module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnDensity
import Mathlib.Tactic.Linarith

/-! # A common return error for all endpoints along a good path -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

/-- Integrated cost in starting labels, with the two area charges separated. -/
def returnCost (A γ : ℝ) (U B : Set Point) :=
  2 * (2 * (ENNReal.ofReal (2 * A) * (diskArea 12 * volume U))) +
    ENNReal.ofReal (2 * π) * (2 * (2 * volume U + ENNReal.ofReal (9 * γ ^ 2) * volume B))

/-- Localize the flow estimate to the swept region D and the holes in its
buffer U. Each trajectory pays only once, even when the endpoint depends
on its label, and the trajectory can run in either direction. -/
theorem return_paths :
    ∃ A > (0 : ℝ), ∀ {n : ℕ} {L γ δ s l r : ℝ} {P : Packing (Fin n) L L} {H : Finset (Fin n)},
      0 ≤ L → 0 < |γ| → |γ| ≤ 1 / 20 → |γ| ≤ δ / 2 → δ ≤ slopeCutoffAngle →
      (∀ i ∈ H, (P.tile i).signedAngle = γ) →
      (∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2) →
      ∀ (F : TransverseFlow (returnVelocity P δ) s) {G : Set ℝ}, MeasurableSet G →
      (∀ y ∈ G, ∀ t ∈ Icc l r, 1 / 2 ≤ F.jacobian t y) →
      ∀ {D U : Set Point}, MeasurableSet D → D ⊆ rect L L → MeasurableSet U →
      (∀ y ∈ G, ∀ t ∈ Icc l r, F.sectionPath y t ∈ D) →
      (∀ y ∈ G, ∀ t ∈ Icc l r, disk (F.sectionPath y t) 10 ∩ gaps P.pinwheelCompletion ⊆ U) →
      ∃ J : ℝ → ℝ≥0∞, Measurable J ∧
        (∫⁻ y, J y) ≤ returnCost A γ U (offHigh P.tile H D) ∧
        ∀ y ∈ G, ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, ∀ w : ℂ,
          ENNReal.ofReal (affineError P.tile (highFrame γ) w (F.sectionPath y b)) ≤
            ENNReal.ofReal (affineError P.tile (highFrame γ) w (F.sectionPath y a)) + J y := by
  obtain ⟨A,ha,err⟩ := velocity_error
  refine ⟨A,ha,?_⟩
  intro n L γ δ s l r P H hl pos angle cap hs high low F G mg jac D U md board mu inside buf
  have pd : 0 < δ := by linarith
  have hs' : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨_,_,flow⟩ := packing_flow
  have cv : ContDiff ℝ 1 (returnVelocity P δ) := (flow _ hd pd hs' .vertical).1
  have small (i) : (P.tile i).inclination ≤ δ / 2 := by
    by_cases hi : i ∈ H
    · rw [← UnitSquare.abs_signedAngle,high i hi]
      exact cap
    linarith [low i hi]
  have cut (i) := (small i).trans (show δ / 2 ≤ slopeCutoffAngle by linarith)
  have slope (y) (hy : y ∈ G) (t) (ht : t ∈ Icc l r) (i) :
      let z := F.sectionPath y t
      z ∈ (TransportDirection.vertical.sectionTile (P.tile i)).closedTile →
      |-returnVelocity P δ z - tan (TransportDirection.vertical.sectionTile (P.tile i)).angle| ≤
        A * (localWaste U 10 z).toReal := by
    intro z hi
    have le : wasteAt P.pinwheelCompletion z ≤ (localWaste U 10 z).toReal := by
      apply ENNReal.toReal_mono (localWaste_ne_top U 10 z)
      apply measure_mono
      intro p hp
      exact ⟨hp.1,buf y hy t ht ⟨hp.1,fun h => hp.2 (iUnion_mono
        (fun j => (P.pinwheelCompletion j).openTile_subset_closedTile) h)⟩⟩
    rw [TransportDirection.closedTile_sectionTile] at hi
    unfold returnVelocity
    rw [section_tangent_error,← slopeWeight_eq pd hs' (small i)]
    exact (err _ hd pd hs' (.inl i) z hi).trans (mul_le_mul_of_nonneg_left le ha.le)
  have speed := return_speed hl pos (show |γ| ≤ δ by linarith) hs' high low
  have hv (z) : |returnVelocity P δ z| ≤ 1 / 2 := by linarith [speed z]
  have cf : Continuous (frameRate γ (returnVelocity P δ)) :=
    ((continuous_const.mul cv.continuous).add continuous_const).neg
  obtain ⟨mw,mass⟩ := return_density mu (offHigh_measurable P.tile H md) γ
  obtain ⟨J,mj,cost,bound⟩ := interval_residual F cv P.disjoint (d := .vertical) mg jac ha.le
    (fun z => by rw [Real.norm_eq_abs]; exact hv z) (fun _ _ _ _ i _ => cut i) slope cf mw
    (fun y hy t ht => return_gap (board (inside y hy t ht)) (buf y hy t ht) (hv _))
    (fun y hy t ht => return_tile (inside y hy t ht) high low (speed _))
  rw [mass] at cost
  exact ⟨J,mj,cost,fun y hy a a' b b' =>
    return_error_le F cv.continuous P.disjoint cut (bound y hy a a' b b')⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
