module

public import SquarePacking.HypercubePacking.Separation

/-! # Finite piercing bounds for unit hypercubes

The marks may meet a tile on its boundary. Expanding the centres of a packing
strictly below the test side makes its closed tiles disjoint, so each mark
contributes its weight to at most one tile.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing

open HypercubePacking

variable {d : ℕ} {ι α : Type*} [Fintype ι] [Fintype α] {x L : ℝ}

/-- Total weight of the indexed marks in a closed unit cube. -/
def tileWeight (point : α → Point d) (weight : α → ℕ) (q : UnitCube d) : ℕ := by
  classical exact ∑ j, if point j ∈ q.closedTile then weight j else 0

/-- If every tile receives at least `m` units of weight at side `L`, the
total weight bounds the number of tiles in any strictly smaller packing. -/
theorem card_mul_le_of_weighted_cover (P : Packing d ι x) (hx : 0 ≤ x) (hlt : x < L)
    (point : α → Point d) (weight : α → ℕ) {m : ℕ}
    (cover : ∀ q : UnitCube d, q.closedTile ⊆ container d L → m ≤ tileWeight point weight q) :
    Fintype.card ι * m ≤ ∑ j, weight j := by
  classical
  obtain ⟨y, _, hy, Q, dis⟩ := P.exists_closed_disjoint hx hlt
  have pay (i : ι) : m ≤ tileWeight point weight (Q.tile i) :=
    cover _ ((Q.contained i).trans (Set.Icc_subset_Icc le_rfl (fun _ => hy.le)))
  have single (j : α) : (∑ i, if point j ∈ (Q.tile i).closedTile then weight j else 0)
      ≤ weight j := by
    by_cases hit : ∃ i, point j ∈ (Q.tile i).closedTile
    · obtain ⟨i, hi⟩ := hit
      rw [Finset.sum_eq_single i, ite_eq_left hi]
      · intro i' _ ne
        exact ite_eq_right (fun hi' => Set.disjoint_left.mp (dis ne) hi' hi)
      · simp
    · simp [not_exists.mp hit]
  calc
    _ = ∑ _i : ι, m := by simp
    _ ≤ ∑ i, tileWeight point weight (Q.tile i) := Finset.sum_le_sum fun i _ => pay i
    _ = ∑ j, ∑ i, if point j ∈ (Q.tile i).closedTile then weight j else 0 := by
      unfold tileWeight
      rw [Finset.sum_comm]
    _ ≤ ∑ j, weight j := Finset.sum_le_sum fun j _ => single j

/-- With unit weights it suffices to find a mark in each tile. -/
theorem card_le_of_piercing (P : Packing d ι x) (hx : 0 ≤ x) (hlt : x < L)
    (point : α → Point d)
    (cover : ∀ q : UnitCube d, q.closedTile ⊆ container d L → ∃ j, point j ∈ q.closedTile) :
    Fintype.card ι ≤ Fintype.card α := by
  classical
  have pay (q : UnitCube d) (hq : q.closedTile ⊆ container d L) :
      1 ≤ tileWeight point (fun _ => 1) q := by
    obtain ⟨j, hj⟩ := cover q hq
    unfold tileWeight
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ _, by simp [hj]⟩
  simpa using card_mul_le_of_weighted_cover P hx hlt point (fun _ => 1) pay

/-- A finite set meeting every closed tile bounds the count below the test side. -/
theorem card_le_of_finset (P : Packing d ι x) (hx : 0 ≤ x) (hlt : x < L)
    (marks : Finset (Point d))
    (cover : ∀ q : UnitCube d, q.closedTile ⊆ container d L → ∃ p ∈ marks, p ∈ q.closedTile) :
    Fintype.card ι ≤ marks.card := by
  rw [← Fintype.card_coe]
  apply card_le_of_piercing P hx hlt (fun p : marks => p.val)
  intro q hq
  obtain ⟨p, hp, hit⟩ := cover q hq
  exact ⟨⟨p, hp⟩, hit⟩

end SquarePacking.Piercing
