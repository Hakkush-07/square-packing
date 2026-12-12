module

public import SquarePacking.CubePacking.SideThree.Classification

/-! # The 54-unit budget of the 42 marks -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open Finset

variable {ι : Type*} [Fintype ι] {Q : ι → UnitCube}

/-- Disjoint tiles count each mark in the union of their hit sets exactly once. -/
theorem card_hit_union (hd : Pairwise fun i j => Disjoint (Q i).closedTile (Q j).closedTile)
    {α : Type} [DecidableEq α] (A : ι → Finset α) (p : α → Point3)
    (hit : ∀ i x, x ∈ A i → p x ∈ (Q i).closedTile) :
    (univ.biUnion A).card = ∑ i, (A i).card := by
  apply card_biUnion
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp (hd hij) (hit _ _ hx) (hit _ _ hy)

/-- A mark can pay for at most one closed tile after strict compression. -/
theorem mark_budget (hd : Pairwise fun i j => Disjoint (Q i).closedTile (Q j).closedTile)
    {α : Type} [Fintype α] (A : ι → Finset α) (p : α → Point3)
    (hit : ∀ i x, x ∈ A i → p x ∈ (Q i).closedTile) :
    ∑ i, (A i).card ≤ Fintype.card α := by
  classical
  rw [← card_hit_union hd A p hit]
  exact card_le_univ _

theorem weight_budget (hd : Pairwise fun i j => Disjoint (Q i).closedTile (Q j).closedTile) :
    ∑ i, ((light (Q i)).card + 2 * (mids (Q i)).card) ≤ 54 := by
  rw [sum_add_distrib, ← mul_sum, ← total_weight]
  exact Nat.add_le_add (mark_budget hd _ lightPoint fun _ _ => mem_light.mp)
    (Nat.mul_le_mul_left 2 (mark_budget hd _ edgePoint fun _ _ => mem_mids.mp))

end SquarePacking.CubePacking.Seventeen
