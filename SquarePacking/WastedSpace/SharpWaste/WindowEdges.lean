module

public import SquarePacking.Transport.PhaseIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lateral contacts in a restricted time interval

Only the edge parameters reached by the chosen labels during the
given time interval are charged. U can consist of just the holes
within distance ten of this part of the swept region.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {v : Point → ℝ} {t₀ : ℝ} {tile : ι → UnitSquare}
  {d : TransportDirection} {G I : Set ℝ} {U : Set Point} {C : ℝ}

def lateralContacts (F : TransverseFlow v t₀) (tile : ι → UnitSquare) (d : TransportDirection)
    (G I : Set ℝ) : Set ℝ :=
  {y | y ∈ G ∧ ∃ t ∈ I, ∃ i, F.sectionPath y t ∈ (d.sectionTile (tile i)).lateralEdges}

theorem window_edge_flux (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (mg : MeasurableSet G) (mi : MeasurableSet I)
    (jac : ∀ y ∈ G, ∀ t ∈ I, 1 / 2 ≤ F.jacobian t y)
    (hc : 0 ≤ C)
    (slope : ∀ y ∈ G, ∀ t ∈ I, ∀ i, let z := F.sectionPath y t
      z ∈ (d.sectionTile (tile i)).closedTile →
      |-v z - Real.tan (d.sectionTile (tile i)).angle| ≤ C * (localWaste U 10 z).toReal) :
    volume (lateralContacts F tile d G I) ≤
      2 * (ENNReal.ofReal (2 * C) * (diskArea 12 * volume U)) := by
  let : Countable ι := countable_tiles tile hd
  let frame := d.sectionTile ∘ tile
  have dis : Pairwise fun i j => Disjoint (frame i).openTile (frame j).openTile := by
    intro i j h
    simpa only [frame, Function.comp_apply, TransportDirection.openTile_sectionTile]
      using (hd h).preimage d.physical
  have hl : Continuous F.label := continuous_iff_continuousAt.mpr fun p =>
    (F.hasFDerivAt_label hv p).continuousAt
  let W := {z | F.label z ∈ G ∧ z.2 ∈ I}
  have mw : MeasurableSet W := (mg.preimage hl.measurable).inter (mi.preimage measurable_snd)
  let J := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let S (u : ℝ) (i : ι) := J ∩ (frame i).verticalLine u ⁻¹' W
  let B (u : ℝ) := ⋃ i, (F.label ∘ (frame i).verticalLine u) '' S u i
  have bound (u : ℝ) (hu : u ∈ J) :
      volume (B u) ≤ ENNReal.ofReal (2 * C) * (diskArea 12 * volume U) := by
    have ms (i) : MeasurableSet (S u i) :=
      measurableSet_Icc.inter (mw.preimage ((frame i).continuous_verticalLine u).measurable)
    have pos (i) (_ : (S u i).Nonempty) : Real.cos (frame i).angle ≠ 0 := by
      apply (Real.cos_pos_of_mem_Ioo _).ne'
      apply abs_lt.mp
      rw [show |(frame i).angle| = _ from d.abs_sectionTile_angle (tile i)]
      linarith [(tile i).inclination_le, Real.pi_pos]
    apply (measure_iUnion_le _).trans
    rw [show (12 : ℝ) = 10 + 1 + 1 by norm_num]
    apply tsum_lateralEdge_label_measure_le frame dis U 10 hc F.label (-v)
      (fun z => F.jacobian z.2 (F.label z)) (fun _ => u) (fun _ => hu) (S u) ms
      (fun _ => inter_subset_left) pos (fun _ _ _ => F.hasFDerivAt_label hv _)
    · exact fun i s hs => jac _ hs.2.1 _ hs.2.2
    intro i s hs
    let z := (frame i).verticalLine u s
    have hz : z ∈ (frame i).closedTile := by
      unfold z
      rw [UnitSquare.closedTile, mem_preimage, UnitSquare.coord_verticalLine]
      exact ⟨hu, hs.1⟩
    have p := slope (F.label z) hs.2.1 z.2 hs.2.2 i
    rw [show F.sectionPath (F.label z) z.2 = z from Prod.ext (F.position_label z) rfl] at p
    exact p hz
  rw [two_mul]
  apply le_trans (measure_mono (t := B (-(1 / 2)) ∪ B (1 / 2)) ?_)
  · exact (measure_union_le ..).trans (add_le_add
      (bound _ ⟨le_rfl, by norm_num⟩) (bound _ ⟨by norm_num, le_rfl⟩))
  rintro y ⟨hy, t, ht, i, hit⟩
  have side (u s : ℝ) (hs : s ∈ J) (eq : (frame i).verticalLine u s = F.sectionPath y t) :
      y ∈ B u := by
    have lab := (congrArg F.label eq).trans (F.label_position t y)
    refine mem_iUnion.mpr ⟨i, s, ⟨hs, ?_⟩, lab⟩
    rw [mem_preimage, eq]
    exact ⟨by rwa [show F.label (F.sectionPath y t) = y from F.label_position t y], ht⟩
  rcases hit with ⟨s, hs, eq⟩ | ⟨s, hs, eq⟩
  · exact Or.inl (side _ s hs eq)
  · exact Or.inr (side _ s hs eq)

end SquarePacking.WastedSpace.SharpWaste
