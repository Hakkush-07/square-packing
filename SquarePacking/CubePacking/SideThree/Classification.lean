module

public import SquarePacking.CubePacking.SideThree.Central

/-! # The 42-mark covering theorem -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo

@[simp] theorem radial_opposite (v : Vertex) (i j : Direction) :
    radial v (facePoint (side (other v i) i)) j = if j = i then -(1 / 2) else 0 := by
  have h : ∀ v i, (side (other v i) i).val / 2 = i.val ∧
    ((side (other v i) i).val % 2 = 1 ↔ v.val.testBit i.val = false) := by decide +kernel
  simp only [radial, facePoint, (h v i).1, (h v i).2, Fin.val_inj]
  by_cases he : j = i
  · subst j
    cases h' : v.val.testBit i.val <;> norm_num [sign, h']
  · simp [he]

theorem Chart.central {q : UnitCube} (C : Chart q) (hq : q.closedTile ⊆ container 3)
    (hn : MissEdges C.matrix C.x C.y C.z) (hx : C.x ≤ 1 / 2) : Central q := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (C.ordered hq).central hx hn
  constructor
  · apply C.mem
    simpa [radial, origin] using h₀
  intro i
  have of_side (v : Vertex) (a : onFace q (side v i)) :
      onFace q (side 0 i) ∨ onFace q (side 7 i) := by
    have two : ∀ v i, side v i = side 0 i ∨ side v i = side 7 i := by decide +kernel
    rcases two v i with he | he
    · exact .inl (he ▸ a)
    · exact .inr (he ▸ a)
  obtain ⟨k, rfl⟩ := C.p.surjective i
  fin_cases k
  · exact of_side C.v (C.on_face h₁)
  · rcases h₂ with h | h
    · apply of_side C.v
      apply C.mem
      simpa using h
    · apply of_side (other C.v (C.p 1))
      apply C.mem
      simpa [sub_neg_eq_add] using h
  · rcases h₃ with h | h
    · apply of_side C.v
      apply C.mem
      simpa using h
    · apply of_side (other C.v (C.p 2))
      apply C.mem
      simpa [sub_neg_eq_add] using h

/-- Only the four edge midpoints on the nearest face enter the classification. -/
theorem Chart.classify {q : UnitCube} (C : Chart q) (hq : q.closedTile ⊆ container 3)
    (hn : MissEdges C.matrix C.x C.y C.z) : ∃ s, AtSlot q s := by
  rcases le_total C.x (1 / 2) with hx | hx
  · exact ⟨none, C.central hq hn hx⟩
  · exact ⟨some C.v, C.corner hq hn hx⟩

/-- Every tile missing all edge midpoints takes the central slot or a corner slot. -/
theorem classify (q : UnitCube) (hq : q.closedTile ⊆ container 3) (hn : mids q = ∅) :
    ∃ s, AtSlot q s := by
  obtain ⟨C⟩ := Chart.exists_chart q
  apply C.classify hq
  apply C.miss_edges
  intro u i _ _ he
  have := mem_mids.mpr he
  simp [hn] at this

/-- With at most two light marks and no shift, a face centre must be
incident to a captured edge midpoint. -/
theorem incident_face [Orientation.Cover] (q : UnitCube) (hq : q.closedTile ⊆ container 3)
    (hl : (light q).card ≤ 2) (hw : ∀ v i, shifted v i ∉ q.closedTile) :
    ∃ u i j, i ≠ j ∧ edge u i ∈ mids q ∧ onFace q (side u j) := by
  obtain ⟨C⟩ := Chart.exists_chart q
  have hf : onFace q (side C.v (C.p 0)) := by
    rcases (C.ordered hq).light_hit with h | h
    · exact C.on_face h
    obtain ⟨v, _, hv⟩ := C.on_shift h
    exact (hw v _ hv).elim
  by_contra hn
  have hm := C.miss_edges (fun u i hi he hh =>
    hn ⟨u, i, C.p 0, hi, mem_mids.mpr hh, he.symm ▸ hf⟩)
  obtain ⟨_, hs⟩ := C.classify hq hm
  have := hs.three
  omega

theorem three_light (q : UnitCube) (hq : q.closedTile ⊆ container 3) (hn : mids q = ∅) :
    3 ≤ (light q).card := by
  obtain ⟨_, ha⟩ := classify q hq hn
  exact ha.three

/-- No weight at the origin is needed. The 42 marks have total weight 54. -/
theorem three_le_weight [Orientation.Cover] (q : UnitCube) (hq : q.closedTile ⊆ container 3) :
    3 ≤ (light q).card + 2 * (mids q).card := by
  rcases (mids q).eq_empty_or_nonempty with hn | hn
  · exact (three_light q hq hn).trans (Nat.le_add_right ..)
  · have hm := Finset.card_pos.mpr hn
    have hl := Finset.card_pos.mpr (light_hit q hq)
    omega

end SquarePacking.CubePacking.Seventeen
