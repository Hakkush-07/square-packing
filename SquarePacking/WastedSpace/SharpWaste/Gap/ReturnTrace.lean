module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnWindow
public import SquarePacking.WastedSpace.SharpWaste.ComponentMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The vertical phase on a curved end of a high rectangle -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

/-- A full trace estimate in physical width. The only costs beyond the
starting error are the swept hole density and the off-high area times
the square of the high angle. The constant is independent of the width,
duration, cap, leaf and direction of the flight. -/
theorem return_trace :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L γ δ s t₀ a b l r c : ℝ}
      {P : Packing (Fin n) L L} {H : Finset (Fin n)},
      0 ≤ L → 0 < |γ| → |γ| ≤ 1 / 20 → |γ| ≤ δ / 2 → δ ≤ slopeCutoffAngle →
      (∀ i ∈ H, (P.tile i).signedAngle = γ) →
      (∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2) →
      ∀ (F : TransverseFlow (returnVelocity P δ) s)
        (G : TransverseFlow (TransportDirection.horizontal.sectionVelocity
          (capVelocity P.pinwheelCompletion δ)) t₀),
      a ≤ b → l + 2 ≤ r → s ∈ Icc l r →
      (∀ t ∈ Icc l r, F.position t a + 3 ≤ F.position t b) →
      sweptRegion F a b l r ⊆ rect L L →
      ∀ {E : Set ℝ}, MeasurableSet E → (∀ x ∈ E, G.position x c ∈ Icc l r) →
      (∀ x ∈ E, crossingLabel G F c x ∈ Icc a b) → ∀ {w : ℂ}, ‖w‖ = 1 →
      let f := affineError P.tile (highFrame γ) w
      (∫ x in E, f (x,G.position x c)) ≤ (∫ y in Icc a b, f (y,s)) +
        C * Restart.swept F (windowDensity P.pinwheelCompletion) a b l r +
        36 * π * γ ^ 2 * volume.real (offHigh P.tile H (sweptRegion F a b l r)) := by
  obtain ⟨A,ha,paths⟩ := return_paths
  obtain ⟨K,hk,flow⟩ := packing_flow
  refine ⟨holePrice A + 6 * K,add_pos (holePrice_pos ha) (by positivity),?_⟩
  intro n L γ δ s t₀ a b l r c P H hl pos angle cap hs high low F G ab time anchor wide board
    E me ends labels w unit f
  have pd : 0 < δ := by linarith
  have hs' : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨cv,grad,_⟩ := flow _ hd pd hs' .vertical
  let W := Restart.swept F (windowDensity P.pinwheelCompletion) a b l r
  have lr := anchor.1.trans anchor.2
  have nw : 0 ≤ W := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b lr
  have vel : windowCost F a b l r (returnVelocity P δ) ≤ K * W :=
    cost_from_density F ab lr cv (continuous_hole_charge _ 200) (fun p _ => (grad p).trans
      (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) hk.le))
  have speed (z) : ‖returnVelocity P δ z‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    linarith [return_speed hl pos (show |γ| ≤ δ by linarith) hs' high low z]
  obtain ⟨U,mu,holes,cover⟩ := buffered_holes F speed ab time wide
    (measurable_gaps P.pinwheelCompletion)
  have eq : (fun z => (localWaste (gaps P.pinwheelCompletion) 200 z).toReal) =
      windowDensity P.pinwheelCompletion := by
    ext z
    rw [windowDensity,localWaste,localWaste,
      measure_congr (Filter.EventuallyEqSet.rfl.inter (gaps_ae hd))]
  rw [eq] at holes
  let S := sweptRegion F a b l r
  have loc (y) (hy : y ∈ stableLabels F a b l r) (t) (ht : t ∈ Icc l r) :
      F.sectionPath y t ∈ S := ⟨ht,(F.strictMono_position t).monotone.mapsTo_Icc hy.1⟩
  obtain ⟨J,mj,cost,bound⟩ := paths hl pos angle cap hs high low F
    (measurable_stableLabels F cv a b l r) (fun _ hy => hy.2) (measurable_sweptRegion ..)
    board mu loc (fun y hy t ht =>
      (inter_subset_inter (disk_mono _ (by norm_num : (10 : ℝ) ≤ 60)) Subset.rfl).trans
        (cover _ (loc y hy t ht)))
  have fin : volume (offHigh P.tile H S) ≠ ∞ :=
    measure_ne_top_of_subset (sdiff_subset.trans board)
      (by rw [Packing.volume_rect hl]; exact ENNReal.ofReal_ne_top)
  have paid := cost.trans (return_price ha nw holes fin)
  have two (p) : f p ≤ 2 := by
    unfold f
    rw [affineError_eq]
    exact (norm_sub_le ..).trans_eq (by rw [norm_rotatedPhase,unit]; norm_num)
  have step := return_window F G cv (fun _ => rfl) anchor me ends labels
    (measurable_affineError P.disjoint _ _) (fun _ => norm_nonneg _) two mj
    (add_nonneg (mul_nonneg (holePrice_pos ha).le nw) (by positivity)) paid
    (fun y hy t ht => bound y hy s anchor t ht w)
  apply step.trans
  unfold S W at *
  linarith only [vel]

end SquarePacking.WastedSpace.SharpWaste.Gap
