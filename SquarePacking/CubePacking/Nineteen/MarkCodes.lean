module

public import SquarePacking.CubePacking.Nineteen.Marks
public import SquarePacking.CubePacking.SideThree.Marks

/-! # Identifying the 42 marks with the earlier marks minus the origin -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

abbrev Mark := Light ⊕ Edge

def point : Mark → Point3 := Sum.elim lightPoint edgePoint

def weight : Mark → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)

/-- Codes 0 and 4 denote the two shifts of size 0.6, codes 1 and 3 the
two signs of 0.5, and 2 the coordinate of the container centre. -/
def code : Mark → Direction → Fin 5
  | .inl (.inl f), j =>
    if j.val = f.val / 2 then (if f.val % 2 = 1 then 3 else 1) else 2
  | .inl (.inr (v, i)), j =>
    if v.val.testBit j.val then (if j = i then 3 else 4) else (if j = i then 1 else 0)
  | .inr e, j => if j = along e then 2 else (if (base e).val.testBit j.val then 3 else 1)

theorem weight_code : ∀ m, Nineteen.codeWeight (code m) = weight m := by decide +kernel

def old (m : Mark) : Nineteen.Mark :=
  ⟨code m, by rw [weight_code]; cases m <;> decide +revert +kernel⟩

theorem old_point (m : Mark) : Nineteen.point (old m) = point m := by
  funext i
  change 3 / 2 + (Nineteen.tenths (code m i) : ℝ) / 10 = point m i
  rcases m with (f | ⟨v, j⟩) | e
  · simp only [point, Sum.elim_inl, lightPoint, facePoint, code]
    split_ifs <;> norm_num [Nineteen.tenths]
  · simp only [point, Sum.elim_inl, lightPoint, shifted, sign, code]
    split_ifs <;> norm_num [Nineteen.tenths]
  · simp only [point, Sum.elim_inr, edgePoint, sign, code]
    split_ifs <;> norm_num [Nineteen.tenths]

theorem point_injective : Function.Injective point := by
  have hi : ∀ a b, code a = code b → a = b := by decide +kernel
  intro a b h
  rw [← old_point, ← old_point] at h
  exact hi a b (congrArg Subtype.val (Nineteen.point_injective h))

theorem point_ne_origin (m : Mark) : point m ≠ origin := by
  let z : Nineteen.Mark := ⟨fun _ => 2, by decide +kernel⟩
  have hz : Nineteen.point z = origin := by
    funext i
    norm_num [Nineteen.point, z, Nineteen.tenths, origin]
  have hm : ∀ a, code a ≠ fun _ => 2 := by decide +kernel
  rw [← old_point, ← hz]
  exact fun h => hm m (congrArg Subtype.val (Nineteen.point_injective h))

open Finset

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
