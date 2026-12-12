module

public import SquarePacking.HypercubePacking.Product
public import SquarePacking.HypercubePacking.Separation

/-! # Projecting piercing sets along disjoint cubes

Each tile in a packing of the first block selects a disjoint subset of the
marks. Its projection to the second block must pierce every unit cube there.
Coincident projections within a subset can only reduce its cardinality.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing

open HypercubePacking Finset

variable {d e n k : ℕ} {x L : ℝ}

private theorem product_contained {q : UnitCube d} {r : UnitCube e}
    (hq : q.closedTile ⊆ container d L) (hr : r.closedTile ⊆ container e L) :
    (q.product r).closedTile ⊆ container (d + e) L := by
  intro p hp
  obtain ⟨hl, hg⟩ := UnitCube.mem_closedTile_product.mp hp
  exact ⟨(Fin.forall_fin_add _).mpr ⟨(hq hl).1, (hr hg).1⟩,
    (Fin.forall_fin_add _).mpr ⟨(hq hl).2, (hr hg).2⟩⟩

private theorem projection (A : Fin n → Set (Point d))
    (dis : Pairwise fun i j => Disjoint (A i) (A j)) (B : UnitCube e → Set (Point e))
    (lower : ∀ T : Finset (Point e),
      (∀ q : UnitCube e, q.closedTile ⊆ container e L → ∃ p ∈ T, p ∈ B q) → k ≤ T.card)
    (S : Finset (Point (d + e)))
    (hit : ∀ i, ∀ q : UnitCube e, q.closedTile ⊆ container e L →
      ∃ p ∈ S, p ∘ Fin.castAdd e ∈ A i ∧ p ∘ Fin.natAdd d ∈ B q) :
    n * k ≤ S.card := by
  classical
  let marks (i : Fin n) := S.filter fun p => p ∘ Fin.castAdd e ∈ A i
  have cost (i : Fin n) : k ≤ (marks i).card := by
    apply le_trans _ (card_image_le (f := fun p => p ∘ Fin.natAdd d))
    apply lower
    intro q hq
    obtain ⟨p, hp, h₁, h₂⟩ := hit i q hq
    exact ⟨_, mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, h₁⟩, rfl⟩, h₂⟩
  have apart : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint marks := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (dis hij) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  calc
    _ = ∑ _i : Fin n, k := by simp
    _ ≤ ∑ i, (marks i).card := sum_le_sum fun i _ => cost i
    _ = (univ.biUnion marks).card := (card_biUnion apart).symm
    _ ≤ S.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

/-- A packing strictly below side L can be separated before using closed
tiles. Each tile then requires at least k different marks in the product. -/
theorem product_lower_closed (P : Packing d (Fin n) x) (hx : 0 ≤ x) (hlt : x < L)
    (lower : ∀ T : Finset (Point e),
      (∀ q : UnitCube e, q.closedTile ⊆ container e L → ∃ p ∈ T, p ∈ q.closedTile) → k ≤ T.card)
    (S : Finset (Point (d + e)))
    (hit : ∀ q : UnitCube (d + e), q.closedTile ⊆ container (d + e) L →
      ∃ p ∈ S, p ∈ q.closedTile) :
    n * k ≤ S.card := by
  obtain ⟨y, _, hy, Q, dis⟩ := P.exists_closed_disjoint hx hlt
  refine projection (fun i => (Q.tile i).closedTile) dis UnitCube.closedTile lower S ?_
  intro i q hq
  have hi : (Q.tile i).closedTile ⊆ container d L :=
    (Q.contained i).trans (Set.Icc_subset_Icc le_rfl (fun _ => hy.le))
  obtain ⟨p, hp, h⟩ := hit _ (product_contained hi hq)
  exact ⟨p, hp, UnitCube.mem_closedTile_product.mp h⟩

/-- For interior piercing, a packing at side L already has the required
disjointness. The closed tiles must still lie in the container. -/
theorem product_lower_open (P : Packing d (Fin n) L)
    (lower : ∀ T : Finset (Point e),
      (∀ q : UnitCube e, q.closedTile ⊆ container e L → ∃ p ∈ T, p ∈ q.openTile) → k ≤ T.card)
    (S : Finset (Point (d + e)))
    (hit : ∀ q : UnitCube (d + e), q.closedTile ⊆ container (d + e) L →
      ∃ p ∈ S, p ∈ q.openTile) :
    n * k ≤ S.card := by
  refine projection (fun i => (P.tile i).openTile) P.disjoint UnitCube.openTile lower S ?_
  intro i q hq
  obtain ⟨p, hp, h⟩ := hit _ (product_contained (P.contained i) hq)
  exact ⟨p, hp, UnitCube.mem_openTile_product.mp h⟩

end SquarePacking.Piercing
