module

public import SquarePacking.CubePacking.Seventeen.Count
public import SquarePacking.CubePacking.Seventeen.Views

/-! # Labelling the tiles off the edges

A corner slot consumes its shifted triple. The central slot consumes the
origin and at least one face centre on each axis. No slot can be used twice.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.CubePacking.Seventeen

open Finset

structure Slots (P : Room) where
  tag : ↥P.off → Option Vertex
  hit : ∀ t : ↥P.off, AtSlot (P.tile t) (tag t)

namespace Slots

variable {P : Room} (S : Slots P)

theorem exists_slots (P : Room) : Nonempty (Slots P) := by
  have he (t : ↥P.off) := classify _ (P.inside t) (P.mem_off.mp t.property)
  choose tag hit using he
  exact ⟨⟨tag, hit⟩⟩

theorem inj : Function.Injective S.tag := by
  intro i j he
  have hi := S.hit i
  rw [he] at hi
  have hj := S.hit j
  apply Subtype.ext
  cases e : S.tag j with
  | none =>
    rw [e] at hi hj
    exact P.same (show Central _ from hi).1 (show Central _ from hj).1
  | some v =>
    rw [e] at hi hj
    exact P.same (hi.1 0) (hj.1 0)

def occupied := univ.image S.tag
def center := decide (none ∈ S.occupied)
def avail (v : Vertex) := decide (some v ∉ S.occupied)

theorem population_eq : population S.avail + P.off.card = 8 + S.center.toNat := by
  let free := univ.filter (fun v => S.avail v)
  let image := free.image (@some Vertex)
  have hi : image.card = population S.avail := card_image_of_injective _ (Option.some_injective _)
  have hu : S.occupied.card = P.off.card := by
    rw [occupied, card_image_of_injective _ S.inj, card_univ, Fintype.card_coe]
  have h : (S.occupiedᶜ : Finset (Option Vertex)) =
      if none ∈ S.occupied then image else insert none image := by
    ext v
    cases v <;> split <;> simp_all [image, free, avail]
  have hc := card_compl_add_card S.occupied
  have hn : none ∉ image := by simp [image]
  rw [h, hu, Fintype.card_option, Fintype.card_fin] at hc
  unfold center
  split at hc
  · rename_i h
    rw [hi] at hc
    simp [h, Vertex] at hc ⊢
    omega
  · rename_i h
    rw [card_insert_of_notMem hn, hi] at hc
    simp [h, Vertex] at hc ⊢
    omega

theorem free_of_shift {t : Tile} (ht : t ∈ P.active) {v : Vertex} {i : Direction}
    (hit : shifted v i ∈ (P.tile t).closedTile) : S.avail v := by
  simp only [avail, decide_eq_true_eq, occupied, mem_image]
  rintro ⟨u, _, hu⟩
  have h := S.hit u
  rw [hu] at h
  have he := P.same hit (h.1 i)
  exact (mem_compl.mp ht) (he.symm ▸ u.property)

theorem central_tile (hc : S.center) : ∃ t ∈ P.off, Central (P.tile t) := by
  simp only [center, decide_eq_true_eq, occupied, mem_image] at hc
  obtain ⟨u, _, hu⟩ := hc
  exact ⟨u, u.property, by simpa only [hu, AtSlot] using S.hit u⟩

end Slots

/-- A signed view chosen from the actual slots of a normalized packing. -/
structure Diagram (P : Room) (six : Bool) extends Slots P where
  view : View
  mask : Fin 128
  size : P.off.card = if six then 6 else 5
  shape : ShapeMatch toSlots.avail six toSlots.center view mask

namespace Diagram

variable {P : Room} {six : Bool} (D : Diagram P six)

theorem exists_diagram (P : Room) (six : Bool)
    (hc : P.off.card = if six then 6 else 5) : Nonempty (Diagram P six) := by
  obtain ⟨S⟩ := Slots.exists_slots P
  have hp := S.population_eq
  obtain ⟨v, m, hm⟩ := choose_view S.avail six S.center (by cases six <;> simp at hc ⊢ <;> omega)
  exact ⟨⟨S, v, m, hc, hm⟩⟩

def free (v : Vertex) := D.avail (cornerAt D.view v) = true

open Atom

theorem valid_initial {w : Atom → Prop} (hs : ∀ m, w (Atom.shape m) ↔ D.mask = m)
    (hc : w central ↔ D.center = true) (ha : ∀ v, w (available v) ↔ D.free v) :
    Valid w (initial six) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact fun _ => ⟨_, List.mem_map.mpr ⟨_, D.shape.1, rfl⟩, (hs _).mpr rfl⟩
  obtain ⟨s, _, hr⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hr with rfl | hr
  · split
    · simp only [Rule.Valid, List.mem_singleton, forall_eq, exists_eq_left, hs, hc]
      rintro rfl
      exact D.shape.2.1.symm.trans (by assumption)
    · simp only [Rule.Valid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, hs, hc]
      intro h
      have h' := h.1
      subst s
      exact absurd (D.shape.2.1.trans h.2) (by assumption)
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    split
    · simp only [Rule.Valid, List.mem_singleton, forall_eq, exists_eq_left, hs, ha]
      rintro rfl
      exact (D.shape.2.2 v).symm.trans (by assumption)
    · simp only [Rule.Valid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, hs, ha]
      intro h
      have h' := h.1
      subst s
      exact absurd ((D.shape.2.2 v).trans h.2) (by assumption)

end Diagram

end SquarePacking.CubePacking.Seventeen
