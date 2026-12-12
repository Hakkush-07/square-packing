module

public import SquarePacking.CubePacking.Seventeen.Classification
public import SquarePacking.CubePacking.Seventeen.MarkCodes

/-! # Counting the 42 marks and recovering the 43-mark bound -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open Finset

variable {ι : Type*} [Fintype ι] {Q : ι → UnitCube}

/-- A mark can pay for at most one closed tile after strict compression. -/
theorem mark_budget (hd : Pairwise fun i j => Disjoint (Q i).closedTile (Q j).closedTile)
    {α : Type} [Fintype α] (A : ι → Finset α) (p : α → Point3)
    (hit : ∀ i x, x ∈ A i → p x ∈ (Q i).closedTile) :
    ∑ i, (A i).card ≤ Fintype.card α := by
  classical
  have hj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint A := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (hd hij) (hit _ _ hx) (hit _ _ hy)
  rw [← card_biUnion hj]
  exact card_le_univ _

theorem weight_budget (hd : Pairwise fun i j => Disjoint (Q i).closedTile (Q j).closedTile) :
    ∑ i, ((light (Q i)).card + 2 * (mids (Q i)).card) ≤ 54 := by
  rw [sum_add_distrib, ← mul_sum, ← total_weight]
  exact Nat.add_le_add (mark_budget hd _ lightPoint fun _ _ => mem_light.mp)
    (Nat.mul_le_mul_left 2 (mark_budget hd _ edgePoint fun _ _ => mem_mids.mp))

/-- In the equality case each closed tile must receive exactly three units. -/
theorem exact_weight (inside : ∀ i, (Q i).closedTile ⊆ container 3)
    (hd : Pairwise fun i j => Disjoint (Q i).closedTile (Q j).closedTile)
    (hc : Fintype.card ι = 18) (i : ι) :
    (light (Q i)).card + 2 * (mids (Q i)).card = 3 := by
  have pay (j) := three_le_weight _ (inside j)
  apply le_antisymm _ (pay i)
  by_contra! h
  have hl := sum_lt_sum (s := univ) (fun j _ => pay j) ⟨i, mem_univ _, h⟩
  have := hl.trans_le (weight_budget hd)
  norm_num [hc] at this

/-- The earlier 43-mark system adds the origin with weight two. -/
theorem old_weight (q : UnitCube) :
    (light q).card + 2 * (mids q).card ≤ Nineteen.tileWeight q := by
  classical
  let f : Nineteen.Mark → ℕ := fun m =>
    if Nineteen.point m ∈ q.closedTile then Nineteen.codeWeight m.val else 0
  have inj : Function.Injective old := by
    intro x y he
    apply point_injective
    rw [← old_point, ← old_point, he]
  have he (m : Mark) : f (old m) = if point m ∈ q.closedTile then weight m else 0 := by
    dsimp only [f]
    rw [old_point, show Nineteen.codeWeight (old m).val = weight m from weight_code m]
  calc
    _ = ∑ m : Mark, f (old m) := by
      simp_rw [he]
      rw [Fintype.sum_sum_type]
      change _ = (∑ a : Light, if lightPoint a ∈ q.closedTile then 1 else 0) +
        ∑ a : Edge, if edgePoint a ∈ q.closedTile then 2 else 0
      rw [← sum_filter (f := fun _ : Light => (1 : ℕ)), ← sum_filter (f := fun _ : Edge => (2 : ℕ))]
      simp [light, mids, mul_comm]
    _ = ∑ m ∈ univ.image old, f m := (sum_image inj.injOn).symm
    _ ≤ ∑ m, f m := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := rfl

end SquarePacking.CubePacking.Seventeen
