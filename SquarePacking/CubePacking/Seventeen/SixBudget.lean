module

public import SquarePacking.CubePacking.Seventeen.SixChoice

/-! # From a choice of physical marks to the six-tile counting rules -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.Choice

open Atom Finset

variable {P : Room} {D : Diagram P true} (C : Choice D)

def extra : Light → Atom
  | .inl f => extraFace f
  | .inr (v, i) => extraEdge (edge v i)

def points (e : Edge) : Prop := ∃ v i, Sum.inr (v, i) ∈ C.chosen ∧ edge v i = e

def dirty (b : Atom) := ∃ t : ↥P.active, 0 < P.excess t ∧ extra (C.pick t) = b

def truth : Atom → Prop
  | .central => D.center = true
  | .shape m => D.mask = m
  | .available v => D.free v
  | .arrow v i => Sum.inr (v, i) ∈ C.chosen
  | .directed e => C.points e
  | .used f => Sum.inl f ∈ C.chosen
  | .extraEdge e => C.dirty (extraEdge e)
  | .extraFace f => C.dirty (extraFace f)
  | _ => False

private theorem extra_unique [Orientation.Cover] :
    Valid C.truth (unique (edges.map extraEdge ++ faces.map extraFace)) := by
  apply valid_unique (by decide +kernel)
  have get (b : Atom) (hb : b ∈ edges.map extraEdge ++ faces.map extraFace)
      (ht : C.truth b) : C.dirty b := by
    rcases List.mem_append.mp hb with he | hf
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp he
      exact ht
    · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hf
      exact ht
  intro a ha b hb aa bb
  obtain ⟨t, ht, rfl⟩ := get a ha aa
  obtain ⟨u, hu, rfl⟩ := get b hb bb
  have eq : t = u := by
    by_contra hne
    have hl := (Room.sum_two P.excess (Subtype.val_injective.ne hne)).trans
      (P.six_extra D.size)
    omega
  rw [eq]

theorem choose_end {v i} (a : Sum.inr (v, i) ∈ C.chosen) :
    Sum.inr (other v i, i) ∉ C.chosen := by
  intro b
  obtain ⟨t, ht, h⟩ := C.member a
  obtain ⟨u, hu, g⟩ := C.member b
  have h₁ : midpoint D.view (edge v i) ∈ (P.tile t).closedTile := h.2.1
  have h₂ : midpoint D.view (edge (other v i) i) ∈ (P.tile u).closedTile := g.2.1
  rw [edge_other] at h₂
  have he : t = u := Subtype.ext (P.same h₁ h₂)
  have hf : ∀ v i, other v i ≠ v := by decide +kernel
  rw [he, hu] at ht
  exact hf v i (congrArg Prod.fst (Sum.inr.inj ht))

def flags (m : Fin 128) : List Atom :=
  (endpoints.filter fun (v, _) => m.val.testBit v.val).map fun (v, i) => arrow v i

private theorem flag_mem {b : Atom} {m : Fin 128} (h : b ∈ flags m) :
    ∃ v i, b = arrow v i ∧ Sum.inr (v, i) ∈ options m := by
  obtain ⟨⟨v, i⟩, ha, rfl⟩ := List.mem_map.mp h
  exact ⟨v, i, rfl, mem_filter.mpr ⟨mem_univ _, (List.mem_filter.mp ha).2⟩⟩

theorem budget [Orientation.Cover] : Valid C.truth representatives := by
  obtain ⟨U, _, hu, hi, hc⟩ := C.almost_all
  have two {p q : Light} (a : p ∈ options D.mask) (b : q ∈ options D.mask) (ne : p ≠ q) :
      p ∈ U ∨ q ∈ U := by
    by_contra! hn
    exact ne (card_le_one.mp hu _ (mem_sdiff.mpr ⟨a, hn.1⟩) _ (mem_sdiff.mpr ⟨b, hn.2⟩))
  unfold representatives
  refine valid_append (valid_append C.extra_unique ?_) ?_
  · apply valid_map
    rintro ⟨v, i⟩ _ hs
    exact (C.choose_end (v := v) (i := i) (hs (arrow v i) (by simp))
      (hs (arrow (other v i) i) (by simp))).elim
  · apply valid_flat
    intro m hm
    apply valid_append
    · apply valid_map
      rintro ⟨p, q⟩ hpq ht
      have eq : D.mask = m := ht _ (List.mem_singleton_self _)
      subst m
      have hn : ∀ m ∈ shapes true, (flags m).Nodup := by decide +kernel
      obtain ⟨a, b, ne⟩ := mem_pairs hpq (hn _ hm)
      obtain ⟨v, i, rfl, ha⟩ := flag_mem a
      obtain ⟨u, j, rfl, hb⟩ := flag_mem b
      rcases two ha hb (by simpa using ne) with he | he
      · exact ⟨arrow v i, by simp, hi v i he⟩
      · exact ⟨arrow u j, by simp, hi u j he⟩
    · split
      · simp [Valid]
      · rename_i hn
        apply valid_flat
        intro b hb
        apply valid_map
        intro f _ ht
        have eq : D.mask = m := ht _ (List.mem_singleton_self _)
        subst m
        obtain ⟨v, i, rfl, ha⟩ := flag_mem hb
        have h' := hc (by rw [← D.shape.2.1]; exact Bool.eq_false_iff.mpr hn)
        rcases two ha (p := .inr (v, i)) (q := .inl f) (by simp [options]) (by simp) with he | he
        · exact ⟨arrow v i, by simp, hi v i he⟩
        · exact ⟨used f, by simp, by rw [h'] at he; exact he⟩

end SquarePacking.CubePacking.Seventeen.Choice
