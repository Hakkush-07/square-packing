module

public import SquarePacking.Piercing.Planar.Periodic.Faces.CircularOrder
public import SquarePacking.Piercing.Planar.Periodic.Faces.Sites

/-! # Triangulating a cocircular set

Orient each polygon counterclockwise. Join its apex to the endpoints
of every boundary edge not containing it. For a chord directed so that
some site lies to its left, a triangle on that side exists exactly when
the chord is on the boundary or passes through the apex.
-/

@[expose] public section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

variable {P : PeriodicCover 2} {c x y z w : Point 2}

/-- A directed supporting chord. -/
def Rim (P : PeriodicCover 2) (c x y : Point 2) : Prop :=
  ∀ p, OnEmpty P c p → 0 ≤ turn x y p

/-- Positive orientation excludes repeated vertices and zero-area pieces. -/
structure Fan (P : PeriodicCover 2) (c x y z : Point 2) : Prop where
  first : OnEmpty P c x
  second : OnEmpty P c y
  third : OnEmpty P c z
  pos : 0 < turn x y z
  rule : (Apex P c x ∧ Rim P c y z) ∨ (Apex P c y ∧ Rim P c z x) ∨
    (Apex P c z ∧ Rim P c x y)

theorem turn_reverse (x y z : Point 2) : turn x y z = -turn x z y := by
  unfold turn
  ring

theorem Fan.cycle (h : Fan P c x y z) : Fan P c y z x := by
  refine ⟨h.second, h.third, h.first, by rw [← turn_cycle]; exact h.pos, ?_⟩
  rcases h.rule with a | b | d
  · exact Or.inr (Or.inr a)
  · exact Or.inl b
  · exact Or.inr (Or.inl d)

theorem Fan.ne (h : Fan P c x y z) : x ≠ y := by
  rintro rfl
  simpa [turn] using h.pos

theorem Rim.shift (h : Rim P c x y) (u : P.periods) :
    Rim P (c + u.val) (x + u.val) (y + u.val) := by
  intro z hz
  have k := h _ (hz.unshift u.property)
  rw [← turn_add _ _ _ u.val, sub_add_cancel] at k
  exact k

theorem Fan.shift (h : Fan P c x y z) (u : P.periods) :
    Fan P (c + u.val) (x + u.val) (y + u.val) (z + u.val) := by
  refine ⟨h.first.shift u, h.second.shift u, h.third.shift u, by rw [turn_add]; exact h.pos, ?_⟩
  rcases h.rule with a | b | d
  · exact Or.inl ⟨a.1.shift u, a.2.shift u⟩
  · exact Or.inr (Or.inl ⟨b.1.shift u, b.2.shift u⟩)
  · exact Or.inr (Or.inr ⟨d.1.shift u, d.2.shift u⟩)

private theorem first_of_finite {α : Type*} {s : Set α} (hs : s.Finite)
    (r : α → α → Prop) (ne : s.Nonempty)
    (irr : ∀ a, ¬ r a a)
    (tr : ∀ a ∈ s, ∀ b ∈ s, ∀ d ∈ s, r a b → r b d → r a d) :
    ∃ b ∈ s, ∀ a ∈ s, ¬ r a b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty ne).elim
  | @insert a s _ _ ih =>
    by_cases h : s.Nonempty
    · have ins := @Set.mem_insert_of_mem α
      obtain ⟨b, hb, minimal⟩ := ih h (fun x hx y hy z hz =>
        tr x (ins _ hx) y (ins _ hy) z (ins _ hz))
      by_cases rab : r a b
      · refine ⟨a, Set.mem_insert _ _, ?_⟩
        rintro p hp rpa
        rcases Set.mem_insert_iff.mp hp with rfl | hp
        · exact irr p rpa
        · exact minimal p hp (tr p (ins _ hp) a (Set.mem_insert _ _) b (ins _ hb) rpa rab)
      · refine ⟨b, ins _ hb, ?_⟩
        rintro p hp
        rcases Set.mem_insert_iff.mp hp with rfl | hp
        · exact rab
        · exact minimal p hp
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact ⟨a, Set.mem_insert _ _, by simp [irr]⟩

/-- Among the sites to the left of a chord, take the first in the order
based at its head. No other site can lie to the right of the new edge. -/
private theorem next_rim (hw : Wide P) (hx : OnEmpty P c x) (hy : OnEmpty P c y)
    (hz : OnEmpty P c z) (h : 0 < turn x y z) :
    ∃ w, OnEmpty P c w ∧ 0 < turn x y w ∧ Rim P c y w := by
  let s := {p | OnEmpty P c p ∧ 0 < turn x y p}
  have fin : s.Finite := (finite_onEmpty hw c).subset (fun _ hp => hp.1)
  obtain ⟨w, ⟨hw', pos⟩, best⟩ := first_of_finite fin (fun a b => 0 < turn y a b)
    ⟨z, hz, h⟩ (by intro p; simp [turn, mul_comm]) (fun _ ha _ hb _ hd =>
      hy.turn_trans ha.1 hb.1 hd.1)
  refine ⟨w, hw', pos, ?_⟩
  intro p hp
  rw [turn_reverse, neg_nonneg]
  by_contra! k
  apply best p ⟨hp, ?_⟩ k
  rw [turn_cycle]
  exact hy.turn_trans hp hw' hx k (by rw [← turn_cycle]; exact pos)

theorem prev_rim (hw : Wide P) (hx : OnEmpty P c x) (hy : OnEmpty P c y)
    (hz : OnEmpty P c z) (h : 0 < turn x y z) :
    ∃ w, OnEmpty P c w ∧ 0 < turn x y w ∧ Rim P c w x := by
  let s := {p | OnEmpty P c p ∧ 0 < turn x y p}
  have fin : s.Finite := (finite_onEmpty hw c).subset (fun _ hp => hp.1)
  obtain ⟨w, ⟨hw', pos⟩, best⟩ := first_of_finite fin (fun a b => 0 < turn x b a)
    ⟨z, hz, h⟩ (by intro p; simp [turn, mul_comm]) (fun _ ha _ hb _ hd hab hbd =>
      hx.turn_trans hd.1 hb.1 ha.1 hbd hab)
  refine ⟨w, hw', pos, ?_⟩
  intro p hp
  rw [turn_swap, neg_nonneg]
  exact le_of_not_gt fun k => best p ⟨hp, hx.turn_trans hy hw' hp pos k⟩ k

theorem fan_of_chord (hw : Wide P) (hx : OnEmpty P c x) (hy : OnEmpty P c y)
    (hz : OnEmpty P c z) (h : 0 < turn x y z)
    (good : Apex P c x ∨ Apex P c y ∨ Rim P c x y) : ∃ w, Fan P c x y w := by
  by_cases ax : Apex P c x
  · obtain ⟨w, h₁, h₂, h₃⟩ := next_rim hw hx hy hz h
    exact ⟨w, hx, hy, h₁, h₂, Or.inl ⟨ax, h₃⟩⟩
  by_cases ay : Apex P c y
  · obtain ⟨w, h₁, h₂, h₃⟩ := prev_rim hw hx hy hz h
    exact ⟨w, hx, hy, h₁, h₂, Or.inr (Or.inl ⟨ay, h₃⟩)⟩
  obtain ⟨a, ha⟩ := exists_apex hw hx
  have rim := (good.resolve_left ax).resolve_left ay
  have xy : x ≠ y := by rintro rfl; simp [turn] at h
  have xa : x ≠ a := by rintro rfl; exact ax ha
  have ya : y ≠ a := by rintro rfl; exact ay ha
  exact ⟨a, hx, hy, ha.1, (rim a ha.1).lt_of_ne (hx.turn_ne_zero hy ha.1 xy xa ya).symm,
    Or.inr (Or.inr ⟨ha, rim⟩)⟩

end SquarePacking.Piercing.Planar
