module

public import SquarePacking.CubePacking.Seventeen.Transverse
public import SquarePacking.CubePacking.Seventeen.Patch

/-! # The equality case for eighteen tiles

The weight budget is attained. Every light mark is used, and each shifted
triple either belongs to a corner tile or splits among three edge tiles.
Two adjacent corners cannot both split. The moving-point lemma is the sole
remaining input to the two-motion argument.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking

open Seventeen Finset

namespace Eighteen

structure Family where
  tile : Fin 18 → UnitCube
  inside : ∀ t, (tile t).closedTile ⊆ container 3
  apart : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile

namespace Family

variable (P : Family)

theorem weight_eq (t : Fin 18) :
    (light (P.tile t)).card + 2 * (mids (P.tile t)).card = 3 :=
  exact_weight P.inside P.apart (Fintype.card_fin _) t

theorem totals :
    ∑ t, (light (P.tile t)).card = 30 ∧ ∑ t, (mids (P.tile t)).card = 12 := by
  have hl := (mark_budget P.apart _ lightPoint (fun _ _ => mem_light.mp)).trans_eq light_count
  have hm : ∑ t, (mids (P.tile t)).card ≤ 12 :=
    mark_budget P.apart _ edgePoint (fun _ _ => mem_mids.mp)
  have he := sum_congr (s₁ := univ) rfl (fun t _ => P.weight_eq t)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at he
  omega

private theorem full {α : Type} [Fintype α]
    (A : Fin 18 → Finset α) (p : α → Point3)
    (hit : ∀ t x, x ∈ A t → p x ∈ (P.tile t).closedTile)
    (hc : ∑ t, (A t).card = Fintype.card α) (x : α) : ∃ t, x ∈ A t := by
  classical
  have hd : (↑(univ : Finset (Fin 18)) : Set (Fin 18)).PairwiseDisjoint A := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (P.apart hij) (hit _ _ hx) (hit _ _ hy)
  have h : univ.biUnion A = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_biUnion hd, hc, card_univ])
  have hm : x ∈ univ.biUnion A := by rw [h]; exact mem_univ _
  simpa using hm

theorem all_light (a : Light) : ∃ t, a ∈ light (P.tile t) :=
  P.full _ lightPoint (fun _ _ => mem_light.mp) (P.totals.1.trans light_count.symm) a

theorem all_edges (e : Edge) : ∃ t, e ∈ mids (P.tile t) :=
  P.full _ edgePoint (fun _ _ => mem_mids.mp) P.totals.2 e

def off := univ.filter fun t => mids (P.tile t) = ∅

theorem off_count : P.off.card = 6 := by
  have he (t : Fin 18) : (mids (P.tile t)).card + (if t ∈ P.off then 1 else 0) = 1 := by
    have h := P.weight_eq t
    simp only [off, mem_filter, mem_univ, true_and, ← card_eq_zero]
    split <;> omega
  have hs := sum_congr (s₁ := univ) rfl (fun t _ => he t)
  rw [sum_add_distrib, P.totals.2] at hs
  simp at hs
  omega

/-- A corner is free if no tile off the edges occupies its slot. -/
def free (v : Vertex) : Prop := ¬∃ t ∈ P.off, AtSlot (P.tile t) (some v)

private theorem slot_of_shift {t : Fin 18} {v : Vertex} {i : Direction}
    (hi : Sum.inr (v, i) ∈ light (P.tile t)) :
    ∀ s, AtSlot (P.tile t) s → s = some v := by
  intro s hs
  obtain ⟨A, ha, hc, hv⟩ := hs.support
  have h := P.weight_eq t
  have he : A = light (P.tile t) := eq_of_subset_of_card_le ha (by omega)
  exact hv v i (he.symm ▸ hi)

theorem exists_free : ∃ v, P.free v := by
  by_contra! hn
  have h (v) : ∃ t : ↥P.off, AtSlot (P.tile t) (some v) := by
    obtain ⟨t, ht, hs⟩ := not_not.mp (hn v)
    exact ⟨⟨t, ht⟩, hs⟩
  choose t ht using h
  have inj : Function.Injective t := by
    intro v w he
    have hw := ht w
    rw [← he] at hw
    exact Option.some.inj (P.slot_of_shift (i := 0) (v := w) (t := t v)
      (mem_light.mpr (hw.1 0)) _ (ht v))
  have hh := Fintype.card_le_of_injective t inj
  rw [Fintype.card_coe, P.off_count] at hh
  exact absurd hh (by decide)

private def label (s : View) : Light → Light
  | .inl f => .inl (faceAt s f)
  | .inr (v, i) => .inr (cornerAt s v, permute s i)

private theorem label_inj (s : View) : Function.Injective (label s) := by
  rintro (f | ⟨v, i⟩) (g | ⟨w, j⟩) <;>
    simp [label, (face_injective s).eq_iff, (corner_injective s).eq_iff,
      (permute_injective s).eq_iff]

private theorem label_mem {q : UnitCube} {s : View} {a : Light}
    (h : location s a ∈ q.closedTile) : label s a ∈ light q := by
  apply mem_light.mpr
  rcases a with f | ⟨v, i⟩ <;> exact h

/-- On a free corner, all three shifts belong to tiles carrying a single
light mark, each paired with the corresponding edge midpoint. -/
theorem split (s : View) {v : Vertex} (hv : P.free (cornerAt s v)) (i : Direction) :
    ∃ t, (light (P.tile t)).card = 1 ∧ represents (P.tile t) s (.inr (v, i)) := by
  obtain ⟨t, ht⟩ := P.all_light (.inr (cornerAt s v, permute s i))
  have hm : (mids (P.tile t)).Nonempty := by
    by_contra! he
    obtain ⟨a, ha⟩ := classify _ (P.inside t) he
    rw [P.slot_of_shift ht a ha] at ha
    exact hv ⟨t, mem_filter.mpr ⟨mem_univ _, he⟩, ha⟩
  have hc : (light (P.tile t)).card = 1 := by
    have := card_pos.mpr hm
    have := P.weight_eq t
    omega
  obtain ⟨p, hp⟩ := natural_pair _ s (P.inside t) (by omega)
  have he : p = .inr (v, i) := label_inj s
    (card_le_one.mp hc.le _ (label_mem hp.1) _ ht)
  exact ⟨t, hc, he ▸ hp⟩

theorem nonadjacent (s : View) {v : Vertex} (hv : P.free (cornerAt s v)) (i : Direction) :
    ¬P.free (cornerAt s (other v i)) := by
  intro hu
  obtain ⟨t, ht, ha⟩ := P.split s hv i
  obtain ⟨u, _, hb⟩ := P.split s hu i
  have he : t = u := by
    by_contra hn
    have hm : midpoint s (edge (other v i) i) ∈ (P.tile u).closedTile := hb.2.1
    rw [edge_other] at hm
    exact Set.disjoint_left.mp (P.apart hn) ha.2.1 hm
  subst u
  have he := label_inj s (card_le_one.mp ht.le _ (label_mem ha.1) _ (label_mem hb.1))
  have ne : ∀ v i, v ≠ other v i := by decide +kernel
  exact ne v i (congrArg Prod.fst (Sum.inr.inj he))

include P in
theorem impossible (hm : MotionTest) : False := by
  let s : View := (0, 0)
  obtain ⟨w, hw⟩ := P.exists_free
  obtain ⟨v, rfl⟩ := Finite.surjective_of_injective (corner_injective s) w
  choose t hc ht using P.split s hw
  have hd : Pairwise fun i j =>
      Disjoint (P.tile (t i)).closedTile (P.tile (t j)).closedTile := by
    intro i j hn
    apply P.apart
    intro eq
    have hj := label_mem (ht j).1
    rw [← eq] at hj
    have he := label_inj s (card_le_one.mp (hc i).le _ (label_mem (ht i).1) _ hj)
    exact hn (congrArg Prod.snd (Sum.inr.inj he))
  apply two_motions (q := fun i => P.tile (t i)) hd (s := s) (v := v) (fun i => (ht i).1)
  intro i
  obtain ⟨u, hu, hv⟩ := not_not.mp (P.nonadjacent s hw i)
  have he : mids (P.tile u) = ∅ := (mem_filter.mp hu).2
  have ne : t i ≠ u := by
    intro eq
    have h := hc i
    rw [eq] at h
    have := hv.three
    omega
  have hpatch := (P.apart ne).mono_right (patch_subset (P.inside u) he hv.2)
  exact probes_or_motion hm (P.inside _) ((hc i).le.trans (by decide)) (ht i)
    (fun j hn h => Set.disjoint_left.mp (hd hn) h (ht j).1) hpatch

end Family
end Eighteen

/-- The moving-point assertion suffices for the eighteen-cube bound. -/
theorem minimumSide_eighteen_of_geometry
    (hm : MotionTest) : minimumSide 18 = 3 := by
  refine le_antisymm ((minimumSide_mono (by decide : 18 ≤ 3 ^ 3)).trans_eq
    (minimumSide_cube 3)) (le_of_not_gt ?_)
  intro h
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hlt⟩ := minimumSide_lt_iff.mp h
  obtain ⟨y, _, hy, Q, hd⟩ := Packing.exists_closed_disjoint P hx hlt
  let R : Eighteen.Family := ⟨Q.tile, fun i => (Q.contained i).trans
    (Set.Icc_subset_Icc le_rfl (fun _ => hy.le)), hd⟩
  exact R.impossible hm

end SquarePacking.CubePacking
