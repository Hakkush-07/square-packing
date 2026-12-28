module

public import SquarePacking.WastedSpace.SharpWaste.WindowLabels
public import SquarePacking.WastedSpace.SharpWaste.PackingResidual
public import SquarePacking.WastedSpace.SharpWaste.PhysicalPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Phase residual on a whole moving interval

Use the uncut phase on both sections. The good part costs at most
a constant times the local budget in holes. The remaining labels
cost four times the transverse variation of the velocity.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare} {δ : ℝ}

def phaseSection (tile : ι → UnitSquare) (d : TransportDirection) (t x : ℝ) :=
  axialPhase (d.sectionTile ∘ tile) (x, t)

theorem measurable_phaseSection (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) (d : TransportDirection) (t : ℝ) :
    Measurable (phaseSection tile d t) :=
  (measurable_axialPhase (sections_disjoint hd d)).comp (measurable_id'.prodMk measurable_const)

theorem norm_phaseSection (tile : ι → UnitSquare) (d : TransportDirection) (t x : ℝ) :
    ‖phaseSection tile d t x‖ = 1 := norm_axialPhase ..

theorem phase_agreement (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) {d : TransportDirection} {p : Point}
    (low : ∀ i, p ∈ (d.sectionTile (tile i)).closedTile → (tile i).inclination ≤ slopeCutoffAngle) :
    d.phase tile p = phaseSection tile d p.2 p.1 := by
  by_cases member : ∃ i, p ∈ (d.sectionTile (tile i)).openTile
  · obtain ⟨i, hi⟩ := member
    rw [d.phase_on_interior tile hd hi,
      ite_eq_left (low i ((d.sectionTile (tile i)).openTile_subset_closedTile hi))]
    exact (axialPhase_interior (sections_disjoint hd d) (i := i) hi).symm
  push Not at member
  rw [d.phase_outside tile member]
  simp [phaseSection, axialPhase, tileForward, indicator_of_notMem, member]

theorem section_density (tile : ι → UnitSquare) (d : TransportDirection) :
    (fun p => (localWaste (sectionHoles tile d) 200 p).toReal) =
      windowDensity tile ∘ d.physical := by
  ext p
  rw [sectionHoles, d.localWaste_preimage_physical]
  rfl

theorem window_residual :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {t₀ a b l r : ℝ} (F : TransverseFlow v t₀), a ≤ b → l + 2 ≤ r →
      t₀ ∈ Icc l r → (∀ t ∈ Icc l r, F.position t a + 3 ≤ F.position t b) →
      (∀ z ∈ sweptRegion F a b l r, ∀ i, z ∈ (d.sectionTile (tile i)).closedTile →
        (tile i).inclination ≤ δ / 2) →
      ∀ t ∈ Icc l r, let H := phaseSection tile d
        (∫ y in Icc a b, pathResidual (H t₀) (H t) (F.position t)
          (sourceIntegral F t (windowSource tile δ d)) y) ≤
          C * Restart.swept F (windowDensity tile ∘ d.physical) a b l r +
          4 * windowCost F a b l r v := by
  obtain ⟨C, fin, ctrl⟩ := packing_residual
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro ι tile hd δ hp hs d v t₀ a b l r F ab time anchor wide small t ht H
  let : Countable ι := countable_tiles tile hd
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have cv : ContDiff ℝ 1 v := (flow tile hd hp hs' d).1
  have vel (p) : ‖v p‖ ≤ 1 := by
    have n := ((field_regular hd hp hs').2.2 (d.physical p)).2
    have h : 2 * δ ≤ 1 := by linarith [Real.pi_le_four]
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using
      n.trans h
  have mh : MeasurableSet (sectionHoles tile d) :=
    (MeasurableSet.iUnion fun i => (tile i).isClosed_closedTile.measurableSet).compl.preimage
      d.physical.continuous.measurable
  obtain ⟨U, mu, cost, cover⟩ := buffered_holes F vel ab time wide mh
  rw [section_density] at cost
  let G := stableLabels F a b l r
  have loc (y) (hy : y ∈ G) (s) (h : s ∈ Icc l r) : F.sectionPath y s ∈ sweptRegion F a b l r :=
    ⟨h, (F.strictMono_position s).monotone.mapsTo_Icc hy.1⟩
  obtain ⟨D, md, mass, bound⟩ := ctrl tile hd hp hs d F (measurable_stableLabels F cv a b l r)
    (fun _ hy => hy.2) (fun y hy s h => small _ (loc y hy s h)) mu
    (fun y hy s h => (inter_subset_inter (disk_mono _ (by norm_num : (10 : ℝ) ≤ 60))
      Subset.rfl).trans (cover _ (loc y hy s h)))
  let W := Restart.swept F (windowDensity tile ∘ d.physical) a b l r
  have nw : 0 ≤ W := by
    unfold W Restart.swept
    rw [intervalIntegral.integral_of_le (show l ≤ r by linarith)]
    exact integral_nonneg fun _ => integral_nonneg fun _ => ENNReal.toReal_nonneg
  have nv : 0 ≤ windowCost F a b l r v :=
    integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg ENNReal.toReal_nonneg nw)
    (by positivity : 0 ≤ 4 * windowCost F a b l r v))).mp
  rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg nw) (by positivity),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal fin]
  apply le_trans _ (add_le_add (mass.trans (mul_le_mul_right cost _)) le_rfl)
  apply stable_label_cost F cv anchor (fun _ => norm_nonneg _) _ md
  · intro y hy
    have eq (s) (h : s ∈ Icc l r) := phase_agreement hd (d := d) (p := F.sectionPath y s)
      (fun i hi => (small _ (loc y hy s h) i hi).trans (by linarith))
    have step := bound y hy t₀ anchor t ht
    dsimp only [correctedPhase] at step
    rw [eq t ht, eq t₀ anchor, intervalIntegral.integral_same, gridPhase_zero, mul_one,
      ← ofReal_norm] at step
    simpa only [pathResidual, sourceIntegral, H, TransverseFlow.sectionPath, F.initial] using step
  · intro y
    unfold H
    exact (norm_sub_le ..).trans (by norm_num [norm_mul, norm_phaseSection])

end SquarePacking.WastedSpace.SharpWaste
