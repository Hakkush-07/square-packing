module

public import SquarePacking.CubePacking.Seventeen.SixBudget
public import SquarePacking.CubePacking.Seventeen.FaceTest
public import SquarePacking.CubePacking.SideThree.Patch
public import SquarePacking.CubePacking.Seventeen.Obstructions

/-! # Eliminating six tiles off the edges using the moving-point lemma -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

open Atom Finset

theorem Diagram.covered {P : Room} {six : Bool} (D : Diagram P six)
    (hp : CornerPatch) {v : Vertex} (h : ¬D.free v) :
    ∃ t : ↥P.off, D.tag t = some (cornerAt D.view v) ∧
      patch (cornerAt D.view v) ⊆ (P.tile t).closedTile := by
  simp only [Diagram.free, Slots.avail, decide_eq_true_eq, not_not, Slots.occupied, mem_image] at h
  obtain ⟨t, _, eq⟩ := h
  have ht := D.hit t
  rw [eq] at ht
  exact ⟨t, eq, hp _ _ (P.inside t) (P.mem_off.mp t.property) ht.2 ht.1⟩

theorem Diagram.avoids_patch {P : Room} {six : Bool} (D : Diagram P six)
    (hp : CornerPatch) {t : Tile} (ht : t ∈ P.active) {v : Vertex} (h : ¬D.free v) :
    Disjoint (P.tile t).closedTile (patch (cornerAt D.view v)) := by
  obtain ⟨u, _, hu⟩ := D.covered hp h
  have ne : t ≠ u.val := fun eq => mem_compl.mp ht (eq.symm ▸ u.property)
  exact (P.apart ne).mono_right hu

namespace Choice

variable {P : Room} {D : Diagram P true} (C : Choice D)

theorem clean [Orientation.Cover] {t : ↥P.active} (hn : ¬ C.dirty (extra (C.pick t))) :
    (light (P.tile t)).card = 1 := by
  have hs : P.excess t = 0 := Nat.eq_zero_of_not_pos fun ht => hn ⟨t, ht, rfl⟩
  rw [P.excess_active t.property] at hs
  have := card_pos.mpr (light_hit _ (P.inside t))
  omega

private theorem inaccessible [EdgeSegments.Cover] [Orientation.Cover] [Patch.Oblique.Certificate]
    {f : Face} {t : ↥P.active}
    (ht : C.pick t = .inl f) {e : Edge} (he : C.points e) (hi : incident e f)
    (hn : ¬C.dirty (extraEdge e)) :
    midpoint D.view e ∉ (P.tile t).closedTile ∧
    Disjoint (P.tile t).closedTile (segments D.view e f) := by
  obtain ⟨v, i, ha, rfl⟩ := he
  obtain ⟨u, hu, hrep⟩ := C.member ha
  have hne : t.val ≠ u.val := by
    intro e
    rw [show t = u from Subtype.ext e, hu] at ht
    cases ht
  have hdis := P.apart hne
  have hl := C.clean (t := u) (by rw [hu]; exact hn)
  exact ⟨fun hm => Set.disjoint_left.mp hdis hm hrep.2.1,
    hdis.mono_right (edgeSegments _ _ v i _ (P.inside u) hl hrep hi)⟩

theorem opposite
    [EdgeSegments.Cover] [FaceTest.Cover] [Orientation.Cover]
    [Patch.Oblique.Certificate] : Valid C.truth oppositePairs := by
  apply valid_flat
  rintro ⟨v, i⟩ _
  apply valid_map
  intro j hj
  have hne : i ≠ j := Ne.symm (bne_iff_ne.mp (List.mem_filter.mp hj).2)
  let f := side v (third i j)
  let e := edge v i
  let g := edge (other v j) i
  have inc : ∀ v i j, i ≠ j → incident (edge v i) (side v (third i j)) ∧
      incident (edge (other v j) i) (side v (third i j)) := by
    unfold incident
    decide +kernel
  obtain ⟨hi, hg⟩ := inc v i j hne
  intro hw
  by_cases hf : C.dirty (extraFace f)
  · exact ⟨extraFace f, by simp [f], hf⟩
  by_cases he : C.dirty (extraEdge e)
  · exact ⟨extraEdge e, by simp [e], he⟩
  by_cases hd : C.dirty (extraEdge g)
  · exact ⟨extraEdge g, by simp [g], hd⟩
  obtain ⟨t, ht, ht'⟩ := C.member (p := .inl f) (hw (used f) (by simp [f]))
  have h₁ := C.inaccessible ht (hw (directed e) (by simp [e])) hi he
  have h₂ := C.inaccessible ht (hw (directed g) (by simp [g])) hg hd
  have hl := C.clean (t := t) (by rw [ht]; exact hf)
  obtain ⟨p, hp, hm⟩ := faceTest _ D.view v i j hne (P.inside t) hl ht'.1 h₁.1 h₂.1
  exact (hm.elim (Set.disjoint_left.mp h₁.2 hp) (Set.disjoint_left.mp h₂.2 hp)).elim

theorem reject
    [EdgeSegments.Cover] [FaceTest.Cover] [Orientation.Cover]
    [Patch.Oblique.Certificate] [Patch.Triangle.Cover] [Transverse.Cover]
    (C : Choice D) (motion : MotionTest) : False := by
  apply no_assignment true C.truth
  refine valid_append (D.valid_initial (fun _ => Iff.rfl) Iff.rfl (fun _ => Iff.rfl)) ?_
  refine valid_append (valid_append (valid_corners ?_ ?_ ?_) C.budget) C.opposite
  · intro v ha
    choose t equal hit using fun i => C.member (p := .inr (v, i)) (ha i)
    by_contra! hn
    have hd : Pairwise fun i j =>
        Disjoint (P.tile (t i)).closedTile (P.tile (t j)).closedTile := by
      intro i j hne
      apply P.apart
      intro e
      have he : t i = t j := Subtype.ext e
      have eq := (equal i).symm.trans ((congrArg C.pick he).trans (equal j))
      exact hne (congrArg Prod.snd (Sum.inr.inj eq))
    apply two_motions (q := fun i => P.tile (t i)) hd (s := D.view) (v := v) (fun i => (hit i).1)
    intro i
    have hs := (single_le_sum (f := P.excess) (fun _ _ => Nat.zero_le _)
        (mem_univ (t i).val)).trans (P.six_extra D.size)
    rw [P.excess_active (t i).property] at hs
    have hp := D.avoids_patch cornerPatch (t i).property (hn i)
    exact probes_or_motion motion (P.inside _) (by omega) (hit i)
      (fun j ne hw => Set.disjoint_left.mp (hd ne) hw (hit j).1) hp
  · exact fun v i h => C.free (v := v) (i := i) h
  · exact fun v i h => ⟨v, i, h, rfl⟩

end Choice

theorem Room.five_of_geometry
    [EdgeSegments.Cover] [FaceTest.Cover] [Orientation.Cover]
    [Patch.Oblique.Certificate] [Patch.Triangle.Cover] [Transverse.Cover]
    (P : Room) (motion : MotionTest) : P.off.card = 5 := by
  rcases P.off_five_or_six with hc | hc
  · exact hc
  obtain ⟨D⟩ := Diagram.exists_diagram P true hc
  obtain ⟨C⟩ := Choice.exists_choice D
  exact (C.reject motion).elim

end SquarePacking.CubePacking.Seventeen
