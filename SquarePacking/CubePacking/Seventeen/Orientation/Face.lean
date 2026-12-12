module

public import SquarePacking.CubePacking.Seventeen.Orientation.Column

/-! # From projection bounds to containment of the face centre -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen.Orientation

open TwentyTwo

/-- For an almost axial column, the wall bound offsets the transverse displacement. -/
private theorem axial {X Y c w t y : ℝ} (hx : 96 / 100 ≤ X) (hw : 0 ≤ w)
    (unit : X ^ 2 + Y ^ 2 + c ^ 2 = 1) (width : 1 ≤ X ^ 2 + w ^ 2)
    (wall : t ≤ 1 - (X + w) / 2) (hy : 0 ≤ y) (hy' : y ≤ 46 / 100) :
    X * t + Y * y + 13 / 100 * c ≤ 1 / 2 := by
  have he : (Y * y + 13 / 100 * c) ^ 2 ≤ (Y ^ 2 + c ^ 2) * (y ^ 2 + (13 / 100) ^ 2) :=
    by nlinarith only [sq_nonneg (Y * (13 / 100) - c * y)]
  have hr : Y * y + 13 / 100 * c ≤ X * w / 2 := by
    have hh : y ^ 2 + (13 / 100) ^ 2 ≤ X ^ 2 / 4 := by
      linarith only [pow_le_pow_left₀ hy hy' 2, pow_le_pow_left₀ (by norm_num) hx 2]
    have hz : 0 ≤ X * w / 2 := by
      have : 0 ≤ X := by linarith
      positivity
    have hs := mul_le_mul (show Y ^ 2 + c ^ 2 ≤ w ^ 2 by linarith) hh
      (by positivity) (sq_nonneg _)
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) hz).mp
    rw [sq_abs]
    linarith only [he, hs]
  nlinarith only [mul_le_mul_of_nonneg_left wall (show 0 ≤ X by linarith), hr, sq_nonneg (X - 1)]

def agree (x y : ℝ) : Bool := decide (0 ≤ x * y)

private theorem signed_product (x y t v : ℝ) :
    (if agree x y then -(2 * |x| * |y| * t * v) else 2 * |x| * |y| * t * v) =
      -(2 * x * y * t * v) := by
  rw [mul_assoc 2 |x| |y|, ← abs_mul, mul_assoc 2 x y]
  unfold agree
  by_cases h : 0 ≤ x * y
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (lt_of_not_ge h)]

private theorem outside_sq {x y c t u z : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hz : 0 ≤ z) (hz' : z ≤ 13 / 100)
    (safe : Safe |x| |y| |c| t u (agree x y)) :
    t ^ 2 + u ^ 2 + z ^ 2 - (x*t + y*u + c*z) ^ 2 ≤ 1 / 4 := by
  have hr := safe.rest
  rw [signed_product, sq_abs, sq_abs] at hr
  have ha : |x*t + y*u| ≤ |x| * t + |y| * u := by
    simpa only [abs_mul, abs_of_nonneg ht, abs_of_nonneg hu] using abs_add_le (x*t) (y*u)
  have hb : |c*z| ≤ |c| * (13/100) := by
    rw [abs_mul, abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left hz' (abs_nonneg _)
  have hc := mul_le_mul ha hb (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hc
  have hd := (neg_le_abs _).trans hc
  nlinarith only [hr, hd, pow_le_pow_left₀ hz hz' 2, sq_nonneg (c*z)]

private theorem slab_total {R : Mat} (hr : IsFrame R) (t y z : ℝ) :
    ∑ i, slab R t y z i ^ 2 = t ^ 2 + y ^ 2 + z ^ 2 := by
  have a := hr.row_sq 0
  have b := hr.row_sq 1
  have c := hr.row_sq 2
  have d := hr.rows 0 1
  have e := hr.rows 0 2
  have f := hr.rows 1 2
  norm_num [Fin.sum_univ_three, slab] at a b c d e f ⊢
  linear_combination t ^ 2 * a + y ^ 2 * b + z ^ 2 * c + 2*t*y*d + 2*t*z*e + 2*y*z*f

theorem of_safe {R : Mat} (hr : IsFrame R) {l : Axis} {w t y z : ℝ}
    (hw : 0 ≤ w) (hwidth : 1 ≤ |R 0 l| ^ 2 + w ^ 2)
    (wall : t ≤ 1 - (|R 0 l| + w) / 2) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hz' : z ≤ 13 / 100)
    (h : Safe |R 0 l| |R 1 l| |R 2 l| t y (agree (R 0 l) (R 1 l))) :
    Inside R t y z := by
  intro i
  by_cases hi : i = l
  · subst i
    have bound : |R 0 l| * t + |R 1 l| * y + 13 / 100 * |R 2 l| ≤ 1 / 2 := by
      rcases h.face with hf | ⟨hx, hu⟩
      · exact hf
      have hc := hr.col_sq l
      rw [Fin.sum_univ_three] at hc
      exact axial hx hw (by simpa only [sq_abs] using hc) hwidth wall hy hu
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    simp only [abs_mul, abs_of_nonneg ht, abs_of_nonneg hy, abs_of_nonneg hz]
    linarith only [bound, mul_le_mul_of_nonneg_left hz' (abs_nonneg (R 2 l))]
  obtain ⟨k, hlk, hki⟩ : ∃ k, l ≠ k ∧ k ≠ i := by
    revert hi
    fin_cases i <;> fin_cases l <;> decide
  have total := slab_total hr t y z
  rw [sum_three hi hlk hki] at total
  have he := outside_sq ht hy hz hz' h
  change |slab R t y z i| ≤ 1 / 2
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  change t ^ 2 + y ^ 2 + z ^ 2 - slab R t y z l ^ 2 ≤ 1 / 4 at he
  linarith only [total, he, sq_nonneg (slab R t y z k)]

end SquarePacking.CubePacking.Seventeen.Orientation
