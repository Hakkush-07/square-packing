module

public import SquarePacking.CubePacking.TwentyTwo.Marks
import Mathlib.Data.Fin.Tuple.Sort

/-! # Every unit cube in the side-three container contains a marked point -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.TwentyTwo

private def sign (z : ℝ) : ℝ := if z < 0 then -1 else 1

private theorem abs_sign (z : ℝ) : |sign z| = 1 := by unfold sign; split <;> norm_num
private theorem sign_abs (z : ℝ) : sign z * |z| = z := by
  by_cases h : z < 0
  · simp [sign, h, abs_of_neg h]
  · simp [sign, h, abs_of_nonneg (le_of_not_gt h)]

private def reflectDigit (z : ℝ) (i : Axis) : Axis := if z < 0 then Fin.rev i else i

private theorem reflected_middle (z : ℝ) (i : Axis) : reflectDigit z i = 1 ↔ i = 1 := by
  unfold reflectDigit; split <;> fin_cases i <;> decide

private theorem reflected_offset (z : ℝ) (i : Axis)
    : offset (reflectDigit z i) = sign z * offset i := by
  by_cases h : z < 0 <;> fin_cases i <;> norm_num [offset, reflectDigit, sign, h, Fin.rev]

private def restore (p : Equiv.Perm Axis) (z : Axis → ℝ) (m : Mark) : Mark :=
  ⟨fun i => reflectDigit (z i) (m.val (p.symm i)), by
    unfold allowed
    simp only [reflected_middle]
    rw [Equiv.sum_comp p.symm (fun i => if m.val i = 1 then (0 : ℕ) else 1)]
    exact m.prop⟩

/-- The eight vertices, twelve edge midpoints and centre of the central unit cube
form an unavoidable set for arbitrary orientations in the side-three container. -/
theorem twenty_one_point_lemma (q : UnitCube) (hq : q.closedTile ⊆ container 3) :
    ∃ m : Mark, point m ∈ q.closedTile := by
  let z := fun i : Axis => q.center i - 3 / 2
  let v := fun i : Axis => |z i|
  let p := Tuple.sortDesc v
  have hs (i : Axis) : |sign (z i)| = 1 := abs_sign _
  have hsort := Tuple.antitone_sortDesc v
  obtain ⟨m, hm⟩ := sorted_marks ((tile_frame q).signed_permutation p hs) (v := v ∘ p)
    (abs_nonneg _) (hsort (by decide : (1 : Axis) ≤ 2)) (hsort (by decide : (0 : Axis) ≤ 1))
    (signed_center_bound hq p hs)
  refine ⟨restore p z m, mem_of_signed_inside p (sign ∘ z)
    (fun i => v (p i) - offset (m.val i)) ?_ hm⟩
  intro i
  simp only [point, restore, Equiv.symm_apply_apply, reflected_offset, Function.comp_apply]
  have hh := sign_abs (z (p i))
  dsimp [v, z] at hh ⊢
  linarith only [hh]

end SquarePacking.CubePacking.TwentyTwo
