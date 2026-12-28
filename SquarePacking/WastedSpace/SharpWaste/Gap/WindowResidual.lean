module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalResidual
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An integrated physical phase residual for two curved sections of a swept region -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Real

/-- A window pays only its swept waste and the phase source error
on the swept region itself. There is no pointwise Jacobian condition. -/
theorem phase_window :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L γ δ σ s r a b l u c d : ℝ}
      {P : Packing (Fin n) L L} {w : Point → ℝ}
      {F : TransverseFlow (returnVelocity P δ) s} {G : TransverseFlow w r} {X : Set ℝ},
    0 ≤ L → δ ≤ slopeCutoffAngle → PhaseAngles P δ σ γ → TransversePair F G →
    a ≤ b → l + 2 ≤ u → s ∈ Icc l u →
    (∀ t ∈ Icc l u, F.position t a + 3 ≤ F.position t b) →
    MeasurableSet X → (∀ x ∈ X, crossingLabel G F c x ∈ Icc a b) →
    (∀ x ∈ X, G.position x c ∈ Icc l u) →
    (∀ x ∈ X, G.position (carryX F G c d x) d ∈ Icc l u) →
    ∃ E, Measurable E ∧ PhysicalResidual F G σ γ c d X E ∧
      (∫⁻ x in X, E x) ≤ ENNReal.ofReal
        (C * Restart.swept F (windowDensity P.pinwheelCompletion) a b l u) +
        ENNReal.ofReal (2 * π) * (2 * ∫⁻ z in sweptRegion F a b l u,
          ENNReal.ofReal (sourceError P δ σ γ z)) := by
  obtain ⟨A,fa,flight⟩ := phase_flight
  obtain ⟨K,hk,flow⟩ := packing_flow
  refine ⟨A.toReal + 6 * K,by positivity,?_⟩
  intro n L γ δ σ s r a b l u c d P w F G X hl hs shape pair ab time anchor wide mx labels
    start stop
  have hp := (shape.1.trans_le shape.2.1).trans_le shape.single.1
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  let W := Restart.swept F (windowDensity P.pinwheelCompletion) a b l u
  have lr := anchor.1.trans anchor.2
  have nw : 0 ≤ W := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b lr
  obtain ⟨cv,grad,_⟩ := flow _ (P.pinwheelCompletion_disjoint hl hl) hp cap .vertical
  have vel : windowCost F a b l u (returnVelocity P δ) ≤ K * W :=
    cost_from_density F ab lr cv (continuous_hole_charge _ 200) (fun p _ => (grad p).trans
      (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) hk.le))
  have speed (z) : ‖returnVelocity P δ z‖ ≤ 1 :=
    (Real.norm_eq_abs _).trans_le ((pair.slow z).trans (by norm_num))
  have holes : MeasurableSet (sectionHoles P.pinwheelCompletion .vertical) :=
    (MeasurableSet.iUnion fun i =>
      (P.pinwheelCompletion i).isClosed_closedTile.measurableSet).compl
  obtain ⟨U,mu,paid,cover⟩ := buffered_holes F speed ab time wide holes
  have region : FlightRegion F l u (stableLabels F a b l u) (sweptRegion F a b l u) U := by
    refine ⟨measurable_stableLabels F cv a b l u,measurable_sweptRegion ..,mu,?_⟩
    intro y hy t ht
    have mem : F.sectionPath y t ∈ sweptRegion F a b l u :=
      ⟨ht,(F.strictMono_position t).monotone.mapsTo_Icc hy.1⟩
    exact ⟨hy.2 t ht,mem,
      (inter_subset_inter (disk_mono _ (by norm_num : (10 : ℝ) ≤ 60)) Subset.rfl).trans
        (cover _ mem)⟩
  obtain ⟨J,mj,est,cost⟩ := flight hl hp hs shape F region
  obtain ⟨E,me,ok,total⟩ := est.physical pair anchor mx labels start stop mj
  refine ⟨E,me,ok,total.trans ((add_le_add cost le_rfl).trans ?_)⟩
  rw [add_right_comm]
  apply add_le_add _ le_rfl
  change volume U ≤ ENNReal.ofReal W at paid
  apply (add_le_add (mul_le_mul_right paid _)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left vel (by norm_num : (0 : ℝ) ≤ 6)))).trans
  change _ ≤ ENNReal.ofReal ((A.toReal + 6 * K) * W)
  rw [add_mul,mul_assoc (6 : ℝ),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal fa]

end SquarePacking.WastedSpace.SharpWaste.Gap
