module

public import SquarePacking.CubePacking.Seventeen.Marks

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

end SquarePacking.CubePacking.Seventeen
