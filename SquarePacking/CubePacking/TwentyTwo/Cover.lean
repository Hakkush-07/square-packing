module

public import SquarePacking.CubePacking.TwentyTwo.Marks
import Mathlib.Data.Fin.Tuple.Sort

/-! # Every unit cube in the side-three container contains a marked point -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.TwentyTwo

private def sign (z : ℝ) : ℝ := if z < 0 then -1 else 1

private theorem abs_sign (z : ℝ) : |sign z| = 1 := by unfold sign; split <;> norm_num
private theorem sign_sq (z : ℝ) : sign z ^ 2 = 1 := by unfold sign; split <;> norm_num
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

private def normalized (R : Mat) (p : Equiv.Perm Axis) (z : Axis → ℝ) : Mat :=
  fun i j => sign (z (p i)) * R (p i) j

private theorem normalized_frame {R : Mat} (hr : IsFrame R) (p : Equiv.Perm Axis) (z : Axis → ℝ) :
    IsFrame (normalized R p z) := by
  apply frame_of_rows
  intro i k
  calc
    _ = sign (z (p i)) * sign (z (p k)) * (∑ j, R (p i) j * R (p k) j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; unfold normalized; ring
    _ = _ := by
      rw [hr.rows]
      by_cases he : i = k
      · subst k; simpa only [↓reduceIte, mul_one, ← sq] using sign_sq (z (p i))
      · simp [he, p.injective.ne he]

private theorem normalized_width (R : Mat) (p : Equiv.Perm Axis) (z : Axis → ℝ) (i : Axis) :
    width (normalized R p z) i = width R (p i) := by simp [width, normalized, abs_mul, abs_sign]

/-- The eight vertices, twelve edge midpoints and centre of the central unit cube
form an unavoidable set for arbitrary orientations in the side-three container. -/
theorem twenty_one_point_lemma (q : UnitCube) (hq : q.closedTile ⊆ container 3) :
    ∃ m : Mark, point m ∈ q.closedTile := by
  let z := fun i : Axis => q.center i - 3 / 2
  let v := fun i : Axis => |z i|
  let p := Tuple.sortDesc v
  let M := normalized q.heightRow p z
  have hsort := Tuple.antitone_sortDesc v
  have hbound (i : Axis) : v (p i) ≤ 1 / 2 + margin M i := by
    have hh := HypercubePacking.UnitCube.height_center_bounds q hq (p i)
    change width q.heightRow (p i) / 2 ≤ q.center (p i) ∧
      q.center (p i) ≤ 3 - width q.heightRow (p i) / 2 at hh
    change |q.center (p i) - 3 / 2| ≤ 1 / 2 + (1 - width (normalized q.heightRow p z) i / 2)
    rw [normalized_width (q.heightRow : Mat) p z i, abs_le]
    constructor <;> linarith only [hh.1, hh.2]
  obtain ⟨m, hm⟩ := sorted_marks (normalized_frame (tile_frame q) p z) (v := v ∘ p)
    (abs_nonneg _) (hsort (by decide : (1 : Axis) ≤ 2)) (hsort (by decide : (0 : Axis) ≤ 1)) hbound
  let m' := restore p z m
  refine ⟨m', (inside_iff_mem q _).mp ?_⟩
  have hoff (i : Axis) : point m' (p i) - q.center (p i) =
      -(sign (z (p i))) * (v (p i) - offset (m.val i)) := by
    simp only [point, m', restore, Equiv.symm_apply_apply, reflected_offset]
    have hh := sign_abs (z (p i))
    dsimp [v, z] at hh ⊢
    linarith only [hh]
  intro j
  have he : (∑ i, q.heightRow i j * (point m' i - q.center i)) =
      -(∑ i, M i j * (v (p i) - offset (m.val i))) := by
    rw [← Equiv.sum_comp p (fun i => q.heightRow i j * (point m' i - q.center i)),
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hoff]; dsimp [M, normalized]; ring
  have hmj := hm j
  change |M 0 j * (v (p 0) - offset (m.val 0)) + M 1 j * (v (p 1) - offset (m.val 1)) +
    M 2 j * (v (p 2) - offset (m.val 2))| ≤ 1 / 2 at hmj
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at he
  rwa [he, abs_neg]

end SquarePacking.CubePacking.TwentyTwo
