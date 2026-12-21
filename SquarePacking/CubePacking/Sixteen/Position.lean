module

public import SquarePacking.CubePacking.Sixteen.Face
public import SquarePacking.CubePacking.SideThree.Weight
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Generic translation and the two budgets for sixteen cubes -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

/-- Coordinates are still in the original view. -/
structure Position (q : Tiles) : Prop where
  clearance : ∃ δ > (0 : ℝ), ∀ i, (q i).closedTile ⊆ Set.Icc (fun _ => δ) (fun _ => 3 - δ)
  apart : Pairwise fun i j => Disjoint (q i).closedTile (q j).closedTile
  generic : ∀ i (p : Point3), (∀ j, ∃ z : ℤ, p j = (z : ℝ) / 1000) →
    p ∈ (q i).closedTile → p ∈ (q i).openTile

def translate (Q : Tiles) (t : Point3) : Tiles :=
  fun i => { Q i with center := (Q i).center + t }

private theorem translated (Q : Tiles) (t p : Point3) (i) :
    (translate Q t i).coord p = (Q i).coord (p - t) := by
  change (Q i).frame (p - ((Q i).center + t)) = (Q i).frame (p - t - (Q i).center)
  congr 1
  abel

open Set in
theorem exists_position {x : ℝ} (P : Packing (Fin 16) x) (h : x < 3)
    (apart : Pairwise fun i j => Disjoint (P.tile i).closedTile (P.tile j).closedTile) :
    ∃ t, Position (translate P.tile t) := by
  let shift (z : Fin 3 → ℤ) := Homeomorph.subLeft (fun i => (z i : ℝ) / 1000)
  let good (r : Fin 16 × (Fin 3 → ℤ)) :=
    (shift r.2) ⁻¹' (frontier (P.tile r.1).closedTile)ᶜ
  have hd : Dense (⋂ r, good r) := by
    apply dense_iInter_of_isOpen
    · exact fun r => isClosed_frontier.isOpen_compl.preimage (shift r.2).continuous
    intro r
    unfold good
    rw [dense_iff_closure_eq, ← (shift r.2).preimage_closure,
      closure_compl, interior_frontier (P.tile r.1).isClosed_closedTile, compl_empty, preimage_univ]
  let δ := (3 - x) / 3
  have pos : 0 < δ := by unfold δ; linarith
  obtain ⟨t, ht, box⟩ := hd.exists_mem_open
    (isOpen_set_pi finite_univ (s := fun _ => Ioo δ (2 * δ)) (fun _ _ => isOpen_Ioo))
    ⟨fun _ => 3 * δ / 2, fun _ _ => ⟨by linarith, by linarith⟩⟩
  have back (i) (p : Point3) (hp : p ∈ (translate P.tile t i).closedTile) :
      p - t ∈ (P.tile i).closedTile := by
    simpa only [UnitCube.mem_closedTile, translated] using hp
  refine ⟨t, ⟨δ, pos,?_⟩,?_,?_⟩
  · intro i p hp
    obtain ⟨lo, hi⟩ := P.contained i (back i p hp)
    have bounds (j) : δ ≤ p j ∧ p j ≤ 3 - δ := by
      have h₁ : 0 ≤ p j - t j := lo j
      have h₂ : p j - t j ≤ x := hi j
      have ht' : δ < t j ∧ t j < 2 * δ := box j (mem_univ _)
      unfold δ at *
      constructor <;> linarith
    exact ⟨fun j => (bounds j).1, fun j => (bounds j).2⟩
  · exact fun i j ne => Set.disjoint_left.mpr fun p h₁ h₂ =>
      Set.disjoint_left.mp (apart ne) (back i p h₁) (back j p h₂)
  · intro i p hp hit
    choose z hz using hp
    have he : shift z t = p - t := by rw [show p = _ from funext hz]; rfl
    have hb : shift z t ∉ frontier (P.tile i).closedTile := mem_iInter.mp ht (i, z)
    rw [he, mem_frontier_iff_notMem_interior (back i p hit),
      UnitCube.interior_closedTile, not_not] at hb
    simpa only [UnitCube.mem_openTile, translated] using hb

theorem Position.contained {q} (P : Position q) (i) : (q i).closedTile ⊆ container 3 := by
  obtain ⟨δ, pos, inside⟩ := P.clearance
  intro p hp
  obtain ⟨lo, hi⟩ := inside i hp
  exact ⟨fun j => pos.le.trans (lo j), fun j => (hi j).trans (sub_le_self _ pos.le)⟩

open Finset

def misses (q : Tiles) := univ.filter fun i => mids (q i) = ∅
def extra (q : Tiles) (i : Fin 16) :=
  (light (q i)).card - (if i ∈ misses q then 3 else 1)
def repeated (q : Tiles) (i : Fin 16) := (mids (q i)).card - 1

structure Budgets (q : Tiles) : Prop where
  light : 16 + 2 * (misses q).card + ∑ i, extra q i ≤ 30
  edges : 16 + ∑ i, repeated q i ≤ 12 + (misses q).card

set_option linter.concreteInstances false in
theorem Position.budgets [Orientation.Cover] {q} (P : Position q) : Budgets q := by
  have lhs : ∑ i, (light (q i)).card ≤ 30 :=
    (mark_budget P.apart _ lightPoint fun _ _ => mem_light.mp).trans_eq light_count
  have rhs : ∑ i, (mids (q i)).card ≤ 12 :=
    mark_budget P.apart _ edgePoint fun _ _ => mem_mids.mp
  have hl (i) : (light (q i)).card = 1 + (if i ∈ misses q then 2 else 0) + extra q i := by
    unfold extra
    split
    · rename_i hh
      have := three_light _ (P.contained i) (mem_filter.mp hh).2
      omega
    · have := card_pos.mpr (light_hit _ (P.contained i))
      omega
  have hm (i) : 1 + repeated q i = (mids (q i)).card + (if i ∈ misses q then 1 else 0) := by
    simp only [misses, mem_filter, mem_univ, true_and, ← card_eq_zero, repeated]
    split <;> omega
  constructor
  · simp_rw [hl, sum_add_distrib] at lhs
    simpa [← sum_filter, mul_comm] using lhs
  · have key := sum_congr (s₁ := univ) rfl (fun i _ => hm i)
    simp [sum_add_distrib] at key
    omega

theorem Budgets.range {q} (b : Budgets q) : 4 ≤ (misses q).card ∧ (misses q).card ≤ 7 := by
  have := b.edges
  have := b.light
  omega

end SquarePacking.CubePacking.Sixteen
