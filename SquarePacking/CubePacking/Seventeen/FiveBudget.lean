module

public import SquarePacking.CubePacking.Seventeen.Owners

/-! # Face centres and the three spare units of weight -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.Owners

open Atom Finset

variable {P : Room} {D : Diagram P false} (O : Owners D)

private theorem at_center {q : UnitCube} (hc : Central q) (s : View) (i : Direction) :
    onFace q (faceAt s (side 0 i)) ∨ onFace q (faceAt s (side 7 i)) := by
  have hs : ∀ s i, (faceAt s (side 0 i) = side 0 (permute s i) ∧
      faceAt s (side 7 i) = side 7 (permute s i)) ∨
      (faceAt s (side 0 i) = side 7 (permute s i) ∧
       faceAt s (side 7 i) = side 0 (permute s i)) := by decide +kernel
  rcases hs s i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  · exact hc.2 _
  · exact (hc.2 _).symm

theorem valid_faces : Valid O.truth faceBudget := by
  apply valid_append
  · apply valid_map
    intro i _ hs
    obtain ⟨t, ht, hc⟩ := D.toSlots.central_tile (hs central (by simp))
    have miss (f : Face) (hf : O.truth (used f)) : ¬onFace (P.tile t) (faceAt D.view f) := by
      obtain ⟨e, he⟩ := hf
      intro hh
      have eq : O.owner e = t := P.same he hh
      exact mem_compl.mp (O.active e) (eq.symm ▸ ht)
    rcases at_center hc D.view i with h | h
    · exact (miss _ (hs (used (side 0 i)) (by simp)) h).elim
    · exact (miss _ (hs (used (side 7 i)) (by simp)) h).elim
  · apply valid_flat
    intro f _
    apply valid_append
    · have hn : ∀ f, (edges.map (owns · f)).Nodup := by decide +kernel
      apply valid_unique (hn f)
      intro a ha b hb h g
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
      have he : O.owner e = O.owner d := P.same (p := facePoint (faceAt D.view f)) h g
      rw [O.inj he]
    · apply valid_map
      intro e _ h
      exact ⟨used f, by simp, e, h (owns e f) (by simp)⟩

private def packet (v : Vertex) : Finset Light :=
  univ.image (fun i : Direction => (Sum.inr (v, i) : Light))

private theorem packet_size (v : Vertex) : (packet v).card = 3 := by
  rw [packet, card_image_of_injective _ (by intro i j; simp)]
  rfl

private theorem packet_subset {q : UnitCube} {v : Vertex} (ht : tripleAt q v) :
    packet v ⊆ light q := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact mem_light.mpr (ht i)

theorem heavy_cost {e : Edge} (he : O.heavy e) : 2 ≤ P.excess (O.owner e) := by
  obtain ⟨v, i, _, ht⟩ := he
  have hl := card_le_card (packet_subset ht)
  rw [packet_size] at hl
  rw [P.excess_active (O.active e)]
  unfold tile at hl
  omega

theorem complete_heavy {v i} (h : O.complete v i) : O.heavy (edge v i) :=
  ⟨v, i, rfl, h⟩

theorem one_triple [Orientation.Cover] {v i u j} (a : O.complete v i) (b : O.complete u j) :
    triple v i = triple u j := by
  have total := P.five_extra D.size
  by_cases he : edge v i = edge u j
  · obtain ⟨rfl, _⟩ := (edges_distinct _ _ _ _).mp he
    by_cases hv : v = u
    · rw [hv]
    have hd : Disjoint (packet (cornerAt D.view v)) (packet (cornerAt D.view u)) := by
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨k, _, rfl⟩ := mem_image.mp hp
      obtain ⟨l, _, e⟩ := mem_image.mp hq
      exact hv (corner_injective _ (congrArg Prod.fst (Sum.inr.inj e.symm)))
    unfold complete at a b
    rw [he] at a
    have hl := card_le_card (union_subset (packet_subset a) (packet_subset b))
    rw [card_union_of_disjoint hd, packet_size, packet_size] at hl
    have he' := (single_le_sum (f := P.excess) (fun _ _ => Nat.zero_le _)
      (mem_univ (O.owner (edge u i)))).trans total
    rw [P.excess_active (O.active _)] at he'
    unfold tile at hl
    omega
  · have := (Room.sum_two P.excess (O.inj.ne he)).trans total
    have ha := O.heavy_cost (O.complete_heavy a)
    have hb := O.heavy_cost (O.complete_heavy b)
    omega

theorem two_exact [Orientation.Cover] {e : Edge} (ha : O.truth hasTriple) (he : O.two e) :
    (light (O.tile e)).card = 2 := by
  obtain ⟨d, hd⟩ := ha
  have hne : d ≠ e := by rintro rfl; exact he.2 hd
  have hs := (Room.sum_two P.excess (O.inj.ne hne)).trans (P.five_extra D.size)
  rw [P.excess_active (O.active e)] at hs
  have hcost := O.heavy_cost hd
  obtain ⟨f, g, hfg, hf, hg⟩ := he.1
  have hlo : 1 < (light (O.tile e)).card := by
    by_contra! hh
    have hq := card_le_one.mp hh (.inl (faceAt D.view f)) (mem_light.mpr hf)
      (.inl (faceAt D.view g)) (mem_light.mpr hg)
    exact hfg (face_injective _ (Sum.inl.inj hq))
  unfold tile at *
  omega

theorem triple_arrow {v i j} (ht : O.complete v i) (ha : O.aims v j) : False := by
  have eq : O.owner (edge v i) = O.owner (edge v j) :=
    P.same (ht (permute D.view j)) ha.1.1
  have hij := ((edges_distinct _ _ _ _).mp (O.inj eq)).1
  subst j
  exact ha.2 (O.complete_heavy ht)

end SquarePacking.CubePacking.Seventeen.Owners

