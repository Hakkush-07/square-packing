module

public import SquarePacking.CubePacking.Seventeen.FiveBudget

/-! # Choosing the roles on the twelve edges -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

open Atom Finset

/-- The remaining assignment test requires at least one shifted mark. -/
structure RoleGeometry : Prop where
  assign (q : UnitCube) (s : View) (v : Vertex) (i : Direction) :
    q.closedTile ⊆ container 3 → mids q = {edgeAt s (edge v i)} →
    ¬fullEnd s (edge v i) q → ¬several s q → (∃ w j, shifted w j ∈ q.closedTile) →
    pointsTo s v i q ∨ pointsTo s (other v i) i q ∨
      ∃ j, j ≠ i ∧ takesFace s (edge v i) (side v j) q

private theorem adjacent_of_no_shift [Orientation.Cover]
    (q : UnitCube) (s : View) (v : Vertex) (i : Direction)
    (hq : q.closedTile ⊆ container 3) (hm : mids q = {edgeAt s (edge v i)})
    (hl : (light q).card ≤ 2) (hw : ∀ w j, shifted w j ∉ q.closedTile) :
    ∃ j, j ≠ i ∧ onFace q (faceAt s (side v j)) := by
  obtain ⟨u, a, b, hab, he, hu⟩ := incident_face q hq hl hw
  rw [hm, mem_singleton, edgeAt_eq] at he
  obtain ⟨rfl, hv⟩ := (edges_distinct _ _ _ _).mp he
  obtain ⟨j, rfl⟩ := Finite.surjective_of_injective (permute_injective s) b
  have hji : j ≠ i := fun h => hab (by rw [h])
  refine ⟨j, hji, ?_⟩
  rw [faceAt_eq]
  have eq : side (cornerAt s v) (permute s j) = side u (permute s j) := by
    rcases hv with hv | hv
    · rw [hv]
    · have other_side : ∀ u a b, a ≠ b → side (other u a) b = side u b := by decide +kernel
      rw [← hv, other_side _ _ _ hab]
  rwa [eq]

/-- If the two light marks are both face centres, at least one is incident
to the unique edge midpoint. -/
theorem adjacent [Orientation.Cover] (q : UnitCube) (s : View) (v : Vertex) (i : Direction)
    (hq : q.closedTile ⊆ container 3) (hm : mids q = {edgeAt s (edge v i)})
    (hf : several s q) (hl : (light q).card = 2) :
    ∃ j, j ≠ i ∧ onFace q (faceAt s (side v j)) := by
  obtain ⟨f, g, hfg, ha, hb⟩ := hf
  have hw (w : Vertex) (k : Direction) : shifted w k ∉ q.closedTile := by
    have hs : ({.inl (faceAt s f), .inl (faceAt s g)} : Finset Light) = light q := by
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_light.mpr ha) (singleton_subset_iff.mpr (mem_light.mpr hb))
      · simp [hl, (face_injective s).ne hfg]
    intro hh
    have he : Sum.inr (w, k) ∈ light q := mem_light.mpr hh
    simp [← hs] at he
  exact adjacent_of_no_shift q s v i hq hm hl.le hw

/-- With no shifted mark, the only face centre gives a valid assignment,
including the two short-segment tests on the face. -/
theorem takesFace_of_no_shift [FaceTest.Cover] [Orientation.Cover]
    (q : UnitCube) (s : View) (v : Vertex) (i : Direction)
    (hq : q.closedTile ⊆ container 3) (hm : mids q = {edgeAt s (edge v i)})
    (hs : ¬ several s q) (hw : ∀ w j, shifted w j ∉ q.closedTile) :
    ∃ j, j ≠ i ∧ takesFace s (edge v i) (side v j) q := by
  have unique {f g : Face} (a : onFace q (faceAt s f)) (b : onFace q (faceAt s g)) :
      f = g := Classical.byContradiction fun e => hs ⟨f,g,e,a,b⟩
  have one : (light q).card ≤ 1 := by
    apply card_le_one.mpr
    rintro (f | ⟨w,k⟩) ha (g | ⟨u,l⟩) hb
    · obtain ⟨f,rfl⟩ := Finite.surjective_of_injective (face_injective s) f
      obtain ⟨g,rfl⟩ := Finite.surjective_of_injective (face_injective s) g
      rw [unique (f := f) (g := g) ((mem_light (p := .inl (faceAt s f))).mp ha)
        ((mem_light (p := .inl (faceAt s g))).mp hb)]
    · exact (hw u l ((mem_light (p := .inr (u,l)) (q := q)).mp hb)).elim
    · exact (hw w k ((mem_light (p := .inr (w,k)) (q := q)).mp ha)).elim
    · exact (hw w k ((mem_light (p := .inr (w,k)) (q := q)).mp ha)).elim
  obtain ⟨j,hj,hf⟩ := adjacent_of_no_shift q s v i hq hm (by omega) hw
  have hpos := card_pos.mpr (light_hit q hq)
  have hl : (light q).card = 1 := by omega
  refine ⟨j,hj,hf,fun g h => unique h hf,?_⟩
  intro w a b hab he heq
  have misses (u : Vertex) : midpoint s (edge u b) ∉ q.closedTile := by
    intro h
    have mem : edgeAt s (edge u b) ∈ mids q := mem_mids.mpr h
    rw [hm, mem_singleton, ← he] at mem
    exact hab ((edges_distinct _ _ _ _).mp ((edge_injective s) mem)).1.symm
  have eq : side w (third b a) = side v j := by
    have comm : ∀ a b, third b a = third a b := by decide +kernel
    rw [comm a b]
    exact heq
  rw [← eq] at hf ⊢
  exact faceTest q s w b a hab.symm hq hl hf (misses _) (misses _)

namespace Owners

variable {P : Room} {D : Diagram P false} (O : Owners D)

theorem valid_exceptional [Orientation.Cover] : Valid O.truth exceptional := by
  unfold exceptional
  refine valid_append (valid_append ?_ ?_) ?_
  · apply valid_unique (by decide +kernel)
    intro a ha b hb h₁ h₂
    obtain ⟨⟨v, i⟩, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨u, j⟩, _, rfl⟩ := List.mem_map.mp hb
    exact O.one_triple (v := v) (i := i) (u := u) (j := j) h₁ h₂
  · apply valid_flat
    rintro ⟨v, i⟩ _
    apply valid_append
    · apply valid_cons
      · intro ht
        exact ⟨hasTriple, by simp, edge v i,
          O.complete_heavy (v := v) (i := i) (ht (triple v i) (by simp))⟩
      apply valid_cons
      · intro ht
        have hh : O.complete v i := ht (triple v i) (by simp)
        exact ⟨available v, by simp, D.toSlots.free_of_shift (O.active _) (hh 0)⟩
      simp [Valid]
    · apply valid_map
      intro j _ ht
      exact (O.triple_arrow (v := v) (i := i) (j := j) (ht (triple v i) (by simp))
        (ht (arrow v j) (by simp))).elim
  · apply valid_flat
    intro e _
    apply valid_map
    intro f _ ht
    have h₂ : O.two e := ht (multiple e) (by simp)
    obtain ⟨a, b, hab, ha, hb⟩ := h₂.1
    by_cases he : a = f
    · subst f
      exact ⟨owns e b, List.mem_map.mpr ⟨b, by simp [faces, Ne.symm hab], rfl⟩, hb⟩
    · exact ⟨owns e a, List.mem_map.mpr ⟨a, by simp [faces, he], rfl⟩, ha⟩

private theorem classify [FaceTest.Cover] [Orientation.Cover]
    (G : RoleGeometry) (v : Vertex) (i : Direction) :
    let e := edge v i
    let u := other v i
    O.aims v i ∨ O.aims u i ∨ O.complete v i ∨ O.complete u i ∨ O.two e ∨
      ∃ j, j ≠ i ∧ O.assignedTo e (side v j) := by
  by_cases hh : O.heavy (edge v i)
  · obtain ⟨u, j, he, ht⟩ := hh
    obtain ⟨hji, hu⟩ := (edges_distinct _ _ _ _).mp he
    subst j
    rcases hu with hu | hu
    · subst u
      exact .inr (.inr (.inl ht))
    · have rev : ∀ u v i, other u i = v → other v i = u := by decide +kernel
      right; right; right; left
      unfold complete
      rw [edge_other, rev u v i hu]
      exact ht
  by_cases hs : several D.view (O.tile (edge v i))
  · exact .inr (.inr (.inr (.inr (.inl ⟨hs, hh⟩))))
  by_cases hw : ∃ w j, shifted w j ∈ (O.tile (edge v i)).closedTile
  · rcases G.assign _ D.view v i (P.inside _) (O.only _) hh hs hw with ha | ha | ha
    · exact .inl ⟨ha, hh⟩
    · right; left
      unfold aims
      rw [edge_other]
      exact ⟨ha, hh⟩
    · exact .inr (.inr (.inr (.inr (.inr ha))))
  push Not at hw
  have ha := takesFace_of_no_shift _ D.view v i (P.inside _) (O.only _) hs hw
  exact .inr (.inr (.inr (.inr (.inr ha))))

theorem valid_roles [FaceTest.Cover] [Orientation.Cover]
    (G : RoleGeometry) : Valid O.truth roles := by
  apply valid_flat
  rintro ⟨v, i⟩ _
  dsimp only
  split
  · apply valid_append
    · apply valid_cons
      · intro _
        rcases O.classify G v i with ha | ha | ha | ha | ha | ⟨j, hj, ha⟩
        · exact ⟨arrow v i, by simp, ha⟩
        · exact ⟨arrow (other v i) i, by simp, ha⟩
        · exact ⟨triple v i, by simp, ha⟩
        · exact ⟨triple (other v i) i, by simp, ha⟩
        · exact ⟨multiple (edge v i), by simp, ha⟩
        · exact ⟨assigned (edge v i) (side v j), List.mem_append.mpr (.inr
            (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨j, by simp [axes, hj], rfl⟩, rfl⟩)), ha⟩
      apply valid_cons
      · intro ht
        have hc : O.two (edge v i) := ht (multiple (edge v i)) (by simp)
        have hl := O.two_exact (ht hasTriple (by simp)) hc
        obtain ⟨j, hj, hf⟩ := adjacent _ D.view v i (P.inside _) (O.only _) hc.1 hl
        exact ⟨_, List.mem_map.mpr ⟨side v j,
          List.mem_map.mpr ⟨j, by simp [axes, hj], rfl⟩, rfl⟩, hf⟩
      simp [Valid]
    · apply valid_map
      intro f _ ht
      have ha : O.assignedTo (edge v i) f := ht (assigned (edge v i) f) (by simp)
      exact ⟨owns (edge v i) f, by simp, ha.1⟩
  · simp [Valid]

end Owners
end SquarePacking.CubePacking.Seventeen
