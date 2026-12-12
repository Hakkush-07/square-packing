module

public import SquarePacking.Piercing.Planar.Periodic.Mesh
import Mathlib.Tactic.Linarith

/-! # Uniqueness of the period shift on a mesh edge

A point of a vertex region is within one unit of its vertex in each
coordinate. Adjacent vertices are at most two units apart. Thus a period
separation greater than four forces compatible shifts across each edge.
-/

@[expose] public section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

/-- Distinct periods differ by more than four in some coordinate. -/
def Wide (P : PeriodicCover 2) : Prop :=
  ∀ u v : P.periods, (∀ i, |u.val i - v.val i| ≤ 4) → u = v

variable {P : PeriodicCover 2}

theorem wide_of_grid {r : ℝ} (hr : 4 < r) (hp : P.GridCell r) : Wide P := by
  intro u v h
  obtain ⟨a, ha⟩ := (show u.val ∈ (gridPeriods 2 r).range by rw [← hp.1]; exact u.property)
  obtain ⟨b, hb⟩ := (show v.val ∈ (gridPeriods 2 r).range by rw [← hp.1]; exact v.property)
  apply Subtype.ext
  rw [← ha, ← hb]
  apply congrArg
  funext i
  by_contra ne
  have hi : 1 ≤ |(a i : ℝ) - b i| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne)
  have he := h i
  rw [← ha, ← hb] at he
  change |(a i : ℝ) * r - b i * r| ≤ 4 at he
  rw [← sub_mul, abs_mul, abs_of_pos (by linarith : 0 < r)] at he
  linarith only [hr, he, mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ r)]

private theorem shift_of_close (hw : Wide P) {R : Frame} {p q t : Point 2} {u v : P.periods}
    (hu : u.val + t ∈ vertexRegion R p) (hv : v.val + t ∈ vertexRegion R q)
    (hpq : ∀ k, |p k - q k| ≤ 2) : u = v := by
  apply hw
  intro k
  have a := abs_le.mp (square_distance hu k)
  have b := abs_le.mp (square_distance hv k)
  simp only [Pi.add_apply] at a b
  rw [abs_le]
  constructor <;> linarith only [a, b, abs_le.mp (hpq k)]

theorem vertex_unique (hw : Wide P) (R : Frame) (p t : Point 2) {u v : P.periods}
    (hu : u.val + t ∈ vertexRegion R p) (hv : v.val + t ∈ vertexRegion R p) : u = v :=
  shift_of_close hw hu hv (by simp)

theorem Mesh.same_shift (M : Mesh P) (hw : Wide P) (i : Fin (2 * M.n)) (j : Fin 3)
    (R : Frame) (t : Point 2) {u v : P.periods}
    (hu : u.val + t ∈ vertexRegion R (M.v i j))
    (hv : v.val + t ∈ vertexRegion R (M.v i (j + 1))) : u = v := by
  apply shift_of_close hw hu hv
  intro k
  have h : sideLength (M.v i) j ≤ Real.sqrt 2 := by
    rw [← M.face_side]
    exact ((M.face i).side_le j).trans (M.face i).c_le
  have hs := pow_le_pow_left₀ (sideLength_nonneg _ _) h 2
  rw [sideLength_sq, Real.sq_sqrt (by norm_num)] at hs
  refine abs_le_of_sq_le_sq ((component_sq_le _ _ k).trans (hs.trans ?_)) (by norm_num)
  norm_num

end SquarePacking.Piercing.Planar
