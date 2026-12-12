module

public import SquarePacking.CubePacking.SideThree.Weight

/-! # Counting marks in a normalized packing of seventeen tiles -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

open Finset

abbrev Tile := Fin 17

/-- The normalized packing supplied by strict compression. -/
structure Room where
  tile : Tile → UnitCube
  inside : ∀ t, (tile t).closedTile ⊆ container 3
  apart : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile

namespace Room

variable (P : Room)

def off := univ.filter fun t => mids (P.tile t) = ∅
def active := P.offᶜ

@[simp] theorem mem_off {t : Tile} : t ∈ P.off ↔ mids (P.tile t) = ∅ := by simp [off]
@[simp] theorem mem_active {t : Tile} : t ∈ P.active ↔ (mids (P.tile t)).Nonempty := by
  simp [active, nonempty_iff_ne_empty]

theorem same {t u : Tile} {p : Point3} (h : p ∈ (P.tile t).closedTile)
    (g : p ∈ (P.tile u).closedTile) : t = u := by
  by_contra he
  exact Set.disjoint_left.mp (P.apart he) h g

theorem light_budget : ∑ i, (light (P.tile i)).card ≤ 30 :=
  (mark_budget P.apart _ lightPoint (fun _ _ => mem_light.mp)).trans_eq light_count

theorem edge_budget : ∑ i, (mids (P.tile i)).card ≤ 12 :=
  mark_budget P.apart _ edgePoint (fun _ _ => mem_mids.mp)

def excess (t : Tile) := (light (P.tile t)).card - (if t ∈ P.off then 3 else 1)
def extraMid (t : Tile) := (mids (P.tile t)).card - 1

theorem accounts [Orientation.Cover] :
    17 + 2 * P.off.card + ∑ t, P.excess t ≤ 30 ∧
    P.active.card + ∑ t, P.extraMid t ≤ 12 ∧ P.active.card + P.off.card = 17 := by
  have he : ∀ t, (light (P.tile t)).card =
      1 + (if t ∈ P.off then 2 else 0) + P.excess t := by
    intro t
    unfold excess
    split
    · rename_i ht
      have := three_light _ (P.inside t) (P.mem_off.mp ht)
      omega
    · have := card_pos.mpr (light_hit _ (P.inside t))
      omega
  have hm : ∀ t, (mids (P.tile t)).card = (if t ∈ P.active then 1 else 0) + P.extraMid t := by
    intro t
    unfold extraMid
    simp only [mem_active, ← card_pos]
    split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · have hl := P.light_budget
    simp_rw [he, sum_add_distrib] at hl
    simpa [← sum_filter, Tile, mul_comm, -mem_off] using hl
  · have hq := P.edge_budget
    simp_rw [hm, sum_add_distrib] at hq
    simpa [← sum_filter, -mem_active] using hq
  · simp [active, Tile]

theorem off_five_or_six [Orientation.Cover] : P.off.card = 5 ∨ P.off.card = 6 := by
  obtain ⟨_, _, _⟩ := P.accounts
  omega

end Room

end SquarePacking.CubePacking.Seventeen
