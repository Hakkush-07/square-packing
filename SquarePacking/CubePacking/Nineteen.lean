module

public import SquarePacking.CubePacking.SideThree.Weight
public import SquarePacking.CubePacking.Nineteen.MarkCodes

/-! # Nineteen unit cubes require a cube of side three

Given the external orientation cover, the shared 42-mark bound gives the
count directly. Adding the origin recovers the 43-mark cover in the animation.
-/

public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking

variable [Seventeen.Orientation.Cover]

/-- The three-unit bound also holds for the 43 marks shown in the animation. -/
theorem Nineteen.mark_cover (q : UnitCube) (hq : q.closedTile ⊆ container 3) :
    3 ≤ Nineteen.tileWeight q :=
  (Seventeen.three_le_weight q hq).trans (Seventeen.old_weight q)

/-- The stronger 42-mark count leaves no surplus for eighteen closed tiles. -/
theorem card_le_eighteen_of_side_lt_three {ι : Type*} [Fintype ι] {x : ℝ}
    (P : Packing ι x) (hx : 0 ≤ x) (hlt : x < 3) : Fintype.card ι ≤ 18 := by
  obtain ⟨y, _, hy, Q, hd⟩ := Packing.exists_closed_disjoint P hx hlt
  have pay (i : ι) := Seventeen.three_le_weight _ ((Q.contained i).trans
    (Set.Icc_subset_Icc le_rfl (fun _ => hy.le)))
  have h : ∑ _i : ι, 3 ≤ (54 : ℕ) :=
    (Finset.sum_le_sum (fun i _ => pay i)).trans (Seventeen.weight_budget hd)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  omega

/-- Eight deletions from the three-by-three-by-three grid still require side three. -/
theorem minimumSide_nineteen : minimumSide 19 = 3 := by
  apply SideThree.of_no_packing (by decide)
  intro x P hx hlt
  have h := card_le_eighteen_of_side_lt_three P hx hlt
  simp at h

theorem minimumSide_eq_three_of_nineteen_le {n : ℕ} (lo : 19 ≤ n) (hi : n ≤ 27) :
    minimumSide n = 3 :=
  SideThree.interval minimumSide_nineteen lo hi

theorem eight_le_cStar_three : 8 ≤ cStar 3 :=
  (le_cStar_iff (by decide) (by decide)).mpr minimumSide_nineteen

end SquarePacking.CubePacking
