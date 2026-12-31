module

public import SquarePacking.SquareCovering.Sharp.Regularity
public import SquarePacking.WastedSpace.SharpWaste.WindowEdges
public import SquarePacking.WastedSpace.SharpWaste.WindowSource
import Mathlib.Tactic.Linarith

/-! # Labels reaching a lateral edge in the completed covering -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection}

/-- Project only the part of each edge reached by active labels in the band.
The estimate allows folds, tangencies and simultaneous contacts. -/
theorem contacts_in (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * (localMass t L 12 p).toReal))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) {G I : Set ℝ}
    (mg : MeasurableSet G) (mi : MeasurableSet I)
    (jac : ∀ y ∈ G, ∀ u ∈ I, 1 / 2 ≤ F.jacobian u y)
    (active : ∀ y ∈ G, ∀ u ∈ I, ‖vector t L δ (d.physical (F.sectionPath y u))‖ ≤ δ / 4)
    {U : Fin n → Set Point}
    (near : ∀ y ∈ G, ∀ u ∈ I, ContainsMass t L U (d.physical (F.sectionPath y u))) :
    volume (lateralContacts F (complete t L) d G I) ≤
      2 * (ENNReal.ofReal (2 * (864 * K)) * (localCount 12 * (∑ j, volume (U j)))) := by
  let tile := complete t L
  let frame := d.sectionTile ∘ tile
  let C := 864 * K
  have hc : 0 ≤ C := by unfold C; positivity
  let v := d.sectionVelocity (speed t L δ)
  have hv := (flow c hl h hp hs d).1
  have cl : Continuous F.label := continuous_iff_continuousAt.mpr fun p =>
    (F.hasFDerivAt_label hv p).continuousAt
  let W := {z | F.label z ∈ G ∧ z.2 ∈ I}
  have mw : MeasurableSet W := (mg.preimage cl.measurable).inter (mi.preimage measurable_snd)
  let J := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let S (u : ℝ) (i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))) := J ∩ (frame i).verticalLine u ⁻¹' W
  let B (u : ℝ) := ⋃ i, (F.label ∘ (frame i).verticalLine u) '' S u i
  have bound (u : ℝ) (hu : u ∈ J) :
      volume (B u) ≤ ENNReal.ofReal (2 * C) * (localCount 12 * (∑ j, volume (U j))) := by
    have ms (i) : MeasurableSet (S u i) :=
      measurableSet_Icc.inter (mw.preimage ((frame i).continuous_verticalLine u).measurable)
    have pos (i) (_ : (S u i).Nonempty) : Real.cos (frame i).angle ≠ 0 := by
      apply (Real.cos_pos_of_mem_Ioo _).ne'
      apply abs_lt.mp
      rw [show |(frame i).angle| = _ from d.abs_sectionTile_angle (tile i)]
      linarith [(tile i).inclination_le, Real.pi_pos]
    apply (measure_iUnion_le _).trans
    let M := fun i => ⨆ p ∈ (tile i).closedTile, (∑ j, localWaste (U j) 12 p)
    apply le_trans _ (mul_le_mul_right (sum_buffer_sup c hl opt (by norm_num : (0 : ℝ) ≤ 12) U)
      (ENNReal.ofReal (2 * C)))
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro i
    rcases (S u i).eq_empty_or_nonempty with empty | ne
    · simp [empty]
    have hit (a : ℝ) (ha : a ∈ S u i) :
        d.physical ((frame i).verticalLine u a) ∈ (tile i).closedTile := by
      have hz : (frame i).verticalLine u a ∈ (frame i).closedTile := by
        rw [UnitSquare.closedTile, mem_preimage, UnitSquare.coord_verticalLine]
        exact ⟨hu, ha.1⟩
      rwa [show frame i = d.sectionTile (tile i) from rfl, d.closedTile_sectionTile] at hz
    let w := fun p => C * (localMass t L 12 (d.physical p)).toReal
    have slope (a : ℝ) (ha : a ∈ S u i) : let z := (frame i).verticalLine u a
        |-v z - Real.tan (frame i).angle| ≤ w z := by
      intro z
      have act := active (F.label z) ha.2.1 z.2 ha.2.2
      rw [show F.sectionPath (F.label z) z.2 = z from Prod.ext (F.position_label z) rfl] at act
      rw [show frame i = d.sectionTile (tile i) from rfl, section_tangent_error]
      unfold w C
      rw [mul_assoc]
      exact (active_comparison c hl h hp hs (incident_near (i := i) (hit a ha)) act).2
    apply (lateralEdge_label_measure_le (frame i) u (ms i) F.label (-v)
      (fun z => F.jacobian z.2 (F.label z)) w (pos i ne)
      (fun _ _ => F.hasFDerivAt_label hv _) (fun _ ha => jac _ ha.2.1 _ ha.2.2) slope).trans
    calc
      _ ≤ ∫⁻ _ in S u i, ENNReal.ofReal (2 * C) * M i := by
        apply setLIntegral_mono' (ms i)
        intro a ha
        dsimp only [w]
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal
          (localMass_ne_top _ _ _ _)]
        apply mul_le_mul_right
        let z := (frame i).verticalLine u a
        have near' := near (F.label z) ha.2.1 z.2 ha.2.2
        rw [show F.sectionPath (F.label z) z.2 = z from Prod.ext (F.position_label z) rfl] at near'
        exact le_iSup₂_of_le _ (hit a ha) near'.bound
      _ ≤ _ := by
        have hvol := measure_mono (μ := volume) (show S u i ⊆ J from inter_subset_left)
        norm_num [J, Real.volume_Icc] at hvol
        simpa using mul_le_mul_right hvol (ENNReal.ofReal (2 * C) * M i)
  rw [two_mul]
  apply le_trans (measure_mono (t := B (-(1 / 2)) ∪ B (1 / 2)) ?_)
  · exact (measure_union_le ..).trans (add_le_add
      (bound _ ⟨le_rfl, by norm_num⟩) (bound _ ⟨by norm_num, le_rfl⟩))
  rintro y ⟨hy, a, ht, i, hit⟩
  have side (u s : ℝ) (hs : s ∈ J) (eq : (frame i).verticalLine u s = F.sectionPath y a) :
      y ∈ B u := by
    have lab := (congrArg F.label eq).trans (F.label_position a y)
    refine mem_iUnion.mpr ⟨i, s, ⟨hs, ?_⟩, lab⟩
    rw [mem_preimage, eq]
    exact ⟨by rwa [show F.label (F.sectionPath y a) = y from F.label_position a y], ht⟩
  rcases hit with ⟨s, hs, eq⟩ | ⟨s, hs, eq⟩
  · exact Or.inl (side _ s hs eq)
  · exact Or.inr (side _ s hs eq)

theorem contacts (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * (localMass t L 12 p).toReal))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) {G I : Set ℝ}
    (mg : MeasurableSet G) (mi : MeasurableSet I)
    (jac : ∀ y ∈ G, ∀ u ∈ I, 1 / 2 ≤ F.jacobian u y)
    (active : ∀ y ∈ G, ∀ u ∈ I, ‖vector t L δ (d.physical (F.sectionPath y u))‖ ≤ δ / 4) :
    volume (lateralContacts F (complete t L) d G I) ≤
      2 * (ENNReal.ofReal (2 * (864 * K)) * (localCount 12 * ENNReal.ofReal (n - L ^ 2))) := by
  rw [← total_remainders c hl]
  exact contacts_in c hl opt hk h hp hs F mg mi jac active
    (U := remainder t L) fun _ _ _ _ _ => inter_subset_right

end SquarePacking.SquareCovering.Sharp
