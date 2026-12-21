module

public import SquarePacking.CubePacking.Sixteen.Isolated

/-! # Counting assignments at the two or three available vertices -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

open Finset

namespace SixMiss.Directions

private def touched (F : Finset Vertex) : Finset Edge :=
  F.biUnion fun v => univ.image (edge v)

private def isolated (F : Finset Vertex) :=
  F.filter fun v => ∀ k, other v k ∉ F

private theorem two_vertices : ∀ v w, v ≠ w →
    (touched {v,w}).card ≤ 5 + (isolated {v,w}).card ∧
    (touched {v,w}).card ≤ 6 := by
  decide +kernel

private theorem three_vertices : ∀ v w z, v ≠ w → v ≠ z → w ≠ z →
    (touched {v,w,z}).card ≤ 7 + (isolated {v,w,z}).card := by
  decide +kernel

variable {q : Tiles} {S : SixMiss q} {D : S.Directions}

/-- Reserve one distinct unassigned incident edge at each isolated
vertex. An edge reserved this way has its other endpoint covered. -/
private theorem bound (h : D.NoFull) :
    (faceFree q).card + (isolated S.free).card ≤ (touched S.free).card := by
  let g := fun i => edge (D.target i) (D.axis i)
  let assigned := univ.image g
  have count : assigned.card = (faceFree q).card := by
    rw [card_image_of_injective _ D.distinct, card_univ, Fintype.card_coe]
  have use : assigned ⊆ touched S.free := by
    apply image_subset_iff.mpr
    exact fun i _ => mem_biUnion.mpr ⟨D.target i,D.free i,mem_image_of_mem _ (mem_univ _)⟩
  have miss (v) (hv : v ∈ isolated S.free) : ∃ j, edge v j ∉ assigned := by
    by_contra! hm
    apply h v (mem_filter.mp hv).2
    intro j
    obtain ⟨i, _, eq⟩ := mem_image.mp (hm j)
    obtain ⟨hi, hi'⟩ := (edges_distinct v j _ _).mp eq.symm
    refine ⟨i, ?_, hi.symm⟩
    exact (hi'.resolve_right fun bad => (mem_filter.mp hv).2 j (bad.symm ▸ D.free i)).symm
  choose! ignored hi using miss
  let skip := fun v => edge v (ignored v)
  have inj : Set.InjOn skip (isolated S.free) := by
    intro v hv w hw eq
    exact ((edges_distinct v _ w _).mp eq).2.resolve_right fun bad =>
      (mem_filter.mp hv).2 _ (bad.symm ▸ (mem_filter.mp hw).1)
  have sub : (isolated S.free).image skip ⊆ touched S.free \ assigned := by
    apply image_subset_iff.mpr
    intro v hv
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v,(mem_filter.mp hv).1,
      mem_image_of_mem _ (mem_univ _)⟩, hi v hv⟩
  have size := card_le_card sub
  rw [card_image_of_injOn inj, card_sdiff_of_subset use, count] at size
  have := card_le_card use
  omega

theorem three (h : D.NoFull) (size : S.free.card = 3) : (faceFree q).card ≤ 7 := by
  obtain ⟨v,w,z,a,b,c,e⟩ := card_eq_three.mp size
  have cap := bound h
  rw [e] at cap
  have := three_vertices v w z a b c
  omega

theorem two (h : D.NoFull) (size : S.free.card = 2) :
    (faceFree q).card ≤ 5 ∧
    ((∀ v ∈ S.free, ∀ i, other v i ∉ S.free) → (faceFree q).card ≤ 4) := by
  obtain ⟨v,w,a,e⟩ := card_eq_two.mp size
  have small := two_vertices v w a
  rw [← e] at small
  have cap := bound h
  refine ⟨by omega, fun apart => ?_⟩
  have all : isolated S.free = S.free := filter_true_of_mem apart
  rw [all] at cap
  omega

end SixMiss.Directions

end SquarePacking.CubePacking.Sixteen
