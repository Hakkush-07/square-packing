module

public import SquarePacking.CubePacking.Sixteen.Roles
public import SquarePacking.CubePacking.Sixteen.Natural

/-! # Six missed tiles leave two or three available corners -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen

open Seventeen Finset
set_option linter.concreteInstances false

def faceFree (q : Tiles) := (misses q)ᶜ.filter (fun i => faceHits (q i) = ∅)

def busy (q : Tiles) := (misses q)ᶜ.filter fun i => faceHits (q i) ≠ ∅

/-- Count the possible central tile separately. A grouped or exceptional
edge with three light marks uses both spare units. -/
structure SixMiss (q : Tiles) where
  slots : ↥(misses q) → Option Vertex
  hit : ∀ i : ↥(misses q), AtSlot (q i) (slots i)
  inj : Function.Injective slots
  six : (misses q).card = 6
  lights : ∑ i, extra q i ≤ 2
  edges : repeats q ≤ 2
  freeCount : 4 + 3 * (if none ∈ univ.image slots then 1 else 0) ≤ (faceFree q).card
  singleFaces : (faceFree q).card = 4 + 3 * (if none ∈ univ.image slots then 1 else 0) →
    used q = 6 ∧ ∀ i ∈ busy q, (faceHits (q i)).card = 1

variable {q : Tiles}

theorem Position.six [Orientation.Cover] (P : Position q) (m : (misses q).card = 6) :
    Nonempty (SixMiss q) := by
  classical
  choose slot hs using fun i : ↥(misses q) =>
    classify _ (P.contained i) (mem_filter.mp i.property).2
  have inj : Function.Injective slot := by
    intro i j eq
    have hi := hs i
    have hj := hs j
    rw [eq] at hi
    apply Subtype.ext
    cases e : slot j with
    | none =>
      rw [e] at hi hj
      exact P.unique (show Central _ from hi).1 (show Central _ from hj).1
    | some v =>
      rw [e] at hi hj
      exact P.unique (hi.1 0) (hj.1 0)
  have b := P.budgets
  have size : (faceFree q).card + (busy q).card = 10 := by
    unfold faceFree busy
    rw [card_filter_add_card_filter_not, card_compl, m]
    rfl
  let cost (i) := (faceHits (q i)).card
  have upper := P.face_budget
  have total : (∑ i ∈ busy q, cost i) +
      3 * (if none ∈ univ.image slot then 1 else 0) ≤ used q := by
    split
    · rename_i h
      obtain ⟨i, _, hi⟩ := mem_image.mp h
      have hc := hs i
      rw [hi] at hc
      have central := Role.costs (r := .centre) (t := q i)
        ⟨(mem_filter.mp i.property).2, hc⟩
      have three : 3 ≤ cost i.val := by
        simpa [Role.assignment, Role.central, Role.pair, (mem_filter.mp i.property).2, cost]
          using central.2.2
      have hn : i.val ∉ busy q := fun hi => mem_compl.mp (mem_filter.mp hi).1 i.property
      have le : ∑ j ∈ insert i.val (busy q), cost j ≤ used q :=
        sum_le_sum_of_subset (subset_univ _)
      rw [sum_insert hn] at le
      omega
    · simp only [mul_zero, add_zero]
      exact sum_le_sum_of_subset (subset_univ _)
  have pos : ∀ i ∈ busy q, 1 ≤ cost i := fun i hi =>
    card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_filter.mp hi).2)
  have low := sum_le_sum pos
  simp only [sum_const, smul_eq_mul, mul_one] at low
  refine ⟨⟨slot, hs, inj, m, by have := b.light; omega,
    by unfold repeats; have := b.edges; omega, ?_, ?_⟩⟩
  · omega
  intro count
  refine ⟨by omega, fun i hi => ?_⟩
  by_contra ne
  have strict : (∑ _ ∈ busy q, 1) < (∑ i ∈ busy q, cost i) :=
    sum_lt_sum pos ⟨i,hi,lt_of_le_of_ne (pos i hi) (Ne.symm ne)⟩
  simp only [sum_const, smul_eq_mul, mul_one] at strict
  omega

namespace SixMiss

variable (S : SixMiss q)

def free := univ.filter (fun v : Vertex => some v ∉ univ.image S.slots)

theorem size : S.free.card = if none ∈ univ.image S.slots then 3 else 2 := by
  let used := univ.image S.slots
  have hu : used.card = 6 := by
    rw [card_image_of_injective _ S.inj, card_univ, Fintype.card_coe, S.six]
  let image := S.free.image (@some Vertex)
  have hi : image.card = S.free.card := card_image_of_injective _ (Option.some_injective _)
  have he : usedᶜ = if none ∈ used then image else insert none image := by
    ext v
    cases v <;> split <;> simp_all [image, free, used]
  have bound := card_compl_add_card used
  rw [he, hu, Fintype.card_option, Fintype.card_fin] at bound
  change S.free.card = if none ∈ used then 3 else 2
  split
  · rename_i h
    simp only [h, ↓reduceIte, hi] at bound
    omega
  · rename_i h
    have hn : none ∉ image := by simp [image]
    simp only [h, ↓reduceIte, card_insert_of_notMem hn, hi] at bound
    omega

theorem available (P : Position q) {i : Fin 16} (active : i ∉ misses q)
    {v : Vertex} {j} (hit : shifted v j ∈ (q i).closedTile) : v ∈ S.free := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro hv
  obtain ⟨t, _, ht⟩ := mem_image.mp hv
  have hh := S.hit t
  rw [ht] at hh
  exact active ((P.unique hit (hh.1 j)).symm ▸ t.property)

include S in
theorem light_bound {i} (active : i ∉ misses q) : (light (q i)).card ≤ 3 := by
  have h := (single_le_sum (f := extra q) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans S.lights
  simp [extra, active] at h
  omega

theorem natural [Orientation.Cover] (P : Position q) {i} (active : i ∈ faceFree q) :
    ∃ v ∈ S.free, ∃ j, shifted v j ∈ (q i).closedTile ∧
      edgePoint (edge v j) ∈ (q i).closedTile ∧ Leading (q i) v j := by
  classical
  have noFace (f) : ¬Seventeen.onFace (q i) f := by
    intro h
    have hf : f ∈ faceHits (q i) := mem_filter.mpr ⟨mem_univ _, h⟩
    simp [(mem_filter.mp active).2] at hf
  have hn := mem_compl.mp (mem_filter.mp active).1
  have ne : mids (q i) ≠ ∅ := fun h => hn (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨v, j, hv, he⟩ := natural_edge _ (P.contained i) ne noFace
  exact ⟨v, S.available P hn hv, j, hv, he⟩

structure Directions (S : SixMiss q) where
  target : ↥(faceFree q) → Vertex
  axis : ↥(faceFree q) → Direction
  free : ∀ i, target i ∈ S.free
  shift : ∀ i : ↥(faceFree q), shifted (target i) (axis i) ∈ (q i).closedTile
  mid : ∀ i : ↥(faceFree q), edgePoint (edge (target i) (axis i)) ∈ (q i).closedTile
  leading : ∀ i : ↥(faceFree q), Leading (q i) (target i) (axis i)
  distinct : Function.Injective fun i => edge (target i) (axis i)

theorem directions [Orientation.Cover] (P : Position q) : Nonempty S.Directions := by
  choose v hv j hs hm hl using fun i : ↥(faceFree q) => S.natural P i.property
  refine ⟨⟨v, j, hv, hs, hm, hl, ?_⟩⟩
  intro i k eq
  have hit := hm i
  change edge (v i) (j i) = edge (v k) (j k) at eq
  rw [eq] at hit
  exact Subtype.ext (P.unique hit (hm k))

end SixMiss
end SquarePacking.CubePacking.Sixteen
