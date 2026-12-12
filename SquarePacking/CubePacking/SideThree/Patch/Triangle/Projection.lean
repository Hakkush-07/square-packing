module

public import SquarePacking.CubePacking.SideThree.Patch.Triangle.Sound

/-! # A bound on the horizontal part of the weighted facet sum

A two-by-two Gram determinant controls the signed area of the horizontal
projections. Once the vertical row is fixed, the sum itself is affine in
the two remaining centre coordinates, so five evaluations suffice.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Triangle
noncomputable section
open TwentyTwo

def row (R : Mat) (i : Axis) : Vec ℝ := ⟨R i 0, R i 1, R i 2⟩
theorem row_sq {R : Mat} (hr : IsFrame R) (i : Axis) : (row R i).sq = 1 := by
  simpa [row, Vec.sq, Vec.dot, Fin.sum_univ_three, pow_two] using hr.row_sq i

def proj (v a b : Vec ℝ) := a.dot b - a.dot v * b.dot v

theorem projected {R : Mat} (hr : IsFrame R) (a b : Vec ℝ) :
    proj (row R 0) a b =
    a.dot (row R 2) * b.dot (row R 2) + a.dot (row R 1) * b.dot (row R 1) := by
  have h₀ := hr.col_sq 0
  have h₁ := hr.col_sq 1
  have h₂ := hr.col_sq 2
  have h₃ := hr.cols 0 1
  have h₄ := hr.cols 0 2
  have h₅ := hr.cols 1 2
  simp [Fin.sum_univ_three] at h₀ h₁ h₂ h₃ h₄ h₅
  unfold proj Vec.dot row
  linear_combination -a.a * b.a * h₀ - a.b * b.b * h₁ - a.c * b.c * h₂ -
    (a.a * b.b + a.b * b.a) * h₃ - (a.a * b.c + a.c * b.a) * h₄ - (a.b * b.c + a.c * b.b) * h₅

set_option maxHeartbeats 800000 in
-- Normalize the full Gram determinant in the nine scalar coordinates.
theorem gram {v : Vec ℝ} (hv : v.sq = 1) (a b : Vec ℝ) :
    proj v a a * proj v b b - (proj v a b)^2 = ((a.cross b).dot v)^2 := by
  unfold proj Vec.cross Vec.dot
  unfold Vec.sq Vec.dot at hv
  linear_combination -((a.a * a.a + a.b * a.b + a.c * a.c) * (b.a * b.a + b.b * b.b + b.c * b.c) -
    (a.a * b.a + a.b * b.b + a.c * b.c)^2) * hv

private theorem planar {p q r s c : ℝ}
    (h : (p * p + q * q) * (r * r + s * s) - (p * r + q * s) ^ 2 = c ^ 2) :
    (p + s)^2 ≤ p * p + q * q + (r * r + s * s) + 2 * |c| := by
  have he : |p * s - q * r| = |c| := by
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs]
    linear_combination h
  rw [← he]
  nlinarith only [le_abs_self (p * s - q * r), sq_nonneg (q - r)]

theorem horizontal {R : Mat} (hr : IsFrame R) (a b : Vec ℝ) :
    (a.dot (row R 2) + b.dot (row R 1))^2 ≤ area (row R 0) a b := by
  have h := gram (row_sq hr 0) a b
  rw [projected hr, projected hr, projected hr] at h
  have he := planar h
  rw [← projected hr, ← projected hr] at he
  unfold area Vec.sq
  unfold proj at he
  linarith only [he]

/-- The five vertices use coordinates scaled by 2000. -/
structure Region (x y : ℝ) : Prop where
  lo : 740 ≤ x
  order : x ≤ y
  hi : y ≤ 1000
  sum : x + y ≤ 1990
  slant : 2930 + y ≤ 5 * x

private theorem interpolate {a b c t : ℝ} (ha : a ≤ c) (hb : b ≤ c)
    (hl : 0 ≤ t) (hu : t ≤ 1) : (1 - t) * a + t * b ≤ c := by
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu), mul_le_mul_of_nonneg_left hb hl]

theorem Region.affine {x y : ℝ} (h : Region x y) (a b c : ℝ)
    (u : 740 * a + 740 * b ≤ c) (v : 740 * a + 770 * b ≤ c)
    (w : 786 * a + 1000 * b ≤ c) (s : 990 * a + 1000 * b ≤ c)
    (t : 995 * a + 995 * b ≤ c) : x * a + y * b ≤ c := by
  obtain ⟨lo, ord, hi, hs, sl⟩ := h
  rcases le_total a 0 with ha | ha
  · rcases le_total y 770 with hy | hy
    · linarith only [mul_le_mul_of_nonpos_right lo ha,
        interpolate (t := (y - 740) / 30) u v (by linarith) (by linarith)]
    · linarith only [mul_le_mul_of_nonpos_right sl ha,
        interpolate (t := (y - 770) / 230) v w (by linarith) (by linarith)]
  · rcases le_total y 995 with hy | hy
    · linarith only [mul_le_mul_of_nonneg_right ord ha,
        interpolate (t := (y - 740) / 255) u t (by linarith) (by linarith)]
    · linarith only [mul_le_mul_of_nonneg_right hs ha,
        interpolate (t := (y - 995) / 5) t s (by linarith) (by linarith)]

def value (R : Mat) (w : Vec ℝ) (x y : ℝ) :=
  (w.first x).dot (row R 2) + (w.second y).dot (row R 1)

theorem bound {R : Mat} (hr : IsFrame R) {w : Vec ℝ} (h : Works (row R 0) w)
    {x y : ℝ} (r : Region x y) : value R w x y ≤ 1000 * capacity (row R 0) w := by
  have at_vertex {s t : ℝ} (g : Good (row R 0) w s t) :
      value R w s t ≤ 1000 * capacity (row R 0) w := by
    have he := (horizontal hr (w.first s) (w.second t)).trans g
    exact le_of_sq_le_sq he (mul_nonneg (by norm_num) h.nonneg)
  have eq (s t : ℝ) : value R w s t =
      s * w.dot (row R 2) + t * w.dot (row R 1) + value R w 0 0 := by
    unfold value Vec.dot Vec.first Vec.second
    ring
  have vert {s t : ℝ} (g : Good (row R 0) w s t) :
      s * w.dot (row R 2) + t * w.dot (row R 1) ≤ 1000 * capacity (row R 0) w - value R w 0 0 :=
    le_sub_iff_add_le.mpr ((eq s t) ▸ at_vertex g)
  rw [eq, ← le_sub_iff_add_le]
  exact r.affine _ _ _ (vert h.a) (vert h.b) (vert h.c) (vert h.d) (vert h.e)

end

end SquarePacking.CubePacking.Seventeen.Patch.Triangle
