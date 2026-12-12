module

public import SquarePacking.Piercing.Planar.Lattice.Geometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A triangular lattice of spacing one meets every closed unit square

Each fundamental parallelogram splits into two equilateral triangles.
The sign of the step chooses the triangle at either end of its long diagonal.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking

def rowSpacing : ℝ := Real.sqrt 3 / 2

theorem rowSpacing_pos : 0 < rowSpacing := by unfold rowSpacing; positivity

theorem rowSpacing_sq : rowSpacing ^ 2 = 3 / 4 := by
  rw [rowSpacing, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- The generators are (1,0) and (1/2,√3/2). -/
def triangularPoint (m n : ℤ) : Point 2 :=
  ![(m : ℝ) + (n : ℝ) / 2, (n : ℝ) * rowSpacing]

private theorem triangle_hit (q : UnitCube 2) (m n e : ℤ) (he : (e : ℝ) ^ 2 = 1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1)
    (hx : q.center 0 = m + (n : ℝ) / 2 + e * (a + b / 2))
    (hy : q.center 1 = (n + e * b) * rowSpacing) :
    ∃ i j : ℤ, triangularPoint i j ∈ q.closedTile := by
  let v : Fin 3 → Point 2 :=
    ![triangularPoint m n, triangularPoint (m + e) n, triangularPoint m (n + e)]
  let w : Fin 3 → ℝ := ![1 - a - b, a, b]
  have hw (i : Fin 3) : 0 ≤ w i := by
    fin_cases i <;> simp [w] <;> linarith only [ha, hb, hs]
  have total : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
  have center : ∑ i, w i • v i = q.center := by
    funext i
    fin_cases i <;> simp [Fin.sum_univ_three, w, v, triangularPoint, hx, hy] <;> ring
  have edges (i j : Fin 3) : (v i 0 - v j 0) ^ 2 + (v i 1 - v j 1) ^ 2 ≤ 1 := by
    have h := congrArg (fun z => (e : ℝ) ^ 2 * z) rowSpacing_sq
    fin_cases i <;> fin_cases j <;> simp [v, triangularPoint, he] <;> linarith only [he, h]
  obtain ⟨i, hi⟩ := diameter_one_hit q v w hw total center edges
  fin_cases i
  · exact ⟨m, n, hi⟩
  · exact ⟨m + e, n, hi⟩
  · exact ⟨m, n + e, hi⟩

/-- Every closed unit square, at any position and orientation, contains a
point of the triangular lattice. -/
theorem triangular_hit (q : UnitCube 2) : ∃ i j : ℤ, triangularPoint i j ∈ q.closedTile := by
  let v := q.center 1 / rowSpacing
  let u := q.center 0 - v / 2
  have hx : q.center 0 = u + v / 2 := by unfold u; ring
  have hy : q.center 1 = v * rowSpacing := (div_mul_cancel₀ _ rowSpacing_pos.ne').symm
  let m := ⌊u⌋
  let n := ⌊v⌋
  let a := u - m
  let b := v - n
  have ha : 0 ≤ a := sub_nonneg.mpr (Int.floor_le _)
  have hb : 0 ≤ b := sub_nonneg.mpr (Int.floor_le _)
  have ha' : a ≤ 1 := (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one u).le)
  have hb' : b ≤ 1 := (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one v).le)
  rcases le_total (a + b) 1 with h | h
  · apply triangle_hit q m n 1 (by norm_num) a b ha hb h
    · push_cast
      unfold a b
      linarith only [hx]
    · push_cast
      unfold b
      linarith only [hy]
  · apply triangle_hit q (m + 1) (n + 1) (-1) (by norm_num) (1 - a) (1 - b)
      (sub_nonneg.mpr ha') (sub_nonneg.mpr hb') (by linarith only [h])
    · push_cast
      unfold a b
      linarith only [hx]
    · push_cast
      unfold b
      linarith only [hy]

end SquarePacking.Piercing.Planar
