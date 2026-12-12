module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Scalar
public import SquarePacking.CubePacking.SideThree.Patch.Vertices

/-! # Recover the three pairs of direction cosines from the signed frame -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique
noncomputable section
open TwentyTwo

structure Parameters (R : Mat) where
  s : ℝ
  c : ℝ
  U : ℝ
  V : ℝ
  D : ℝ
  L : ℝ
  pos : 0 < s
  cs : Circle c s
  uv : Circle U V
  dl : Circle |D| |L|
  first : R 2 0 = s * U
  second : R 2 1 = s * V
  third : R 2 2 = c
  unused : R 1 2 = -(s * D)
  minor : U * R 1 1 - V * R 1 0 = L
  one : R 1 0 = c * D * U - L * V
  two : R 1 1 = c * D * V + L * U
  height : |R 0 2| = s * |L|

variable {R : Mat}

theorem parameters_of_sq (hr : IsFrame R) (ha : 0 ≤ R 2 0) (hb : 0 ≤ R 2 1)
    (hc : 0 ≤ R 2 2) (hp : 0 < R 2 0 ^ 2 + R 2 1 ^ 2) : Nonempty (Parameters R) := by
  let s := Real.sqrt (R 2 0 ^ 2 + R 2 1 ^ 2)
  have hs : 0 < s := by unfold s; positivity
  have hs₂ : s^2 = R 2 0 ^ 2 + R 2 1 ^ 2 := Real.sq_sqrt (by positivity)
  let U := R 2 0 / s
  let V := R 2 1 / s
  let D := -(R 1 2) / s
  let L := U * R 1 1 - V * R 1 0
  have a : R 2 0 = s * U := (mul_div_cancel₀ _ hs.ne').symm
  have b : R 2 1 = s * V := (mul_div_cancel₀ _ hs.ne').symm
  have d : R 1 2 = -(s * D) := by rw [show s * D = -(R 1 2) from mul_div_cancel₀ _ hs.ne', neg_neg]
  have t := hr.row_sq 2
  have u := hr.col_sq 2
  have v := hr.rows 2 1
  simp only [Fin.sum_univ_three, show (2 : TwentyTwo.Axis) ≠ 1 from by decide, ↓reduceIte] at t u v
  have ht : R 2 2 ^ 2 + s^2 = 1 := by linarith only [hs₂, t]
  have uv : U^2 + V^2 = 1 := by
    apply mul_left_cancel₀ (sq_pos_of_pos hs).ne'
    rw [mul_add, ← mul_pow, ← mul_pow, ← a, ← b, mul_one, hs₂]
  have hz : |R 0 2| = s * |L| := by
    rw [← hr.minor (i := 2) (k := 1) (j := 0) (l := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a, b]
    rw [show s * U * R 1 1 - s * V * R 1 0 = s * L by unfold L; ring, abs_mul, abs_of_pos hs]
  have dl : |D|^2 + |L|^2 = 1 := by
    apply mul_left_cancel₀ (sq_pos_of_pos hs).ne'
    rw [mul_add, sq_abs, ← mul_pow, ← mul_pow, ← hz, sq_abs, mul_one,
      show s * D = -(R 1 2) from mul_div_cancel₀ _ hs.ne', neg_sq]
    linarith only [ht, u]
  have hv : U * R 1 0 + V * R 1 1 = R 2 2 * D := by
    apply mul_left_cancel₀ hs.ne'
    rw [a, b, d] at v
    linarith only [v]
  refine ⟨⟨s,R 2 2,U,V,D,L,hs,⟨hc,hs.le,ht⟩,⟨div_nonneg ha hs.le,div_nonneg hb hs.le,uv⟩,
    ⟨abs_nonneg _, abs_nonneg _, dl⟩, a, b, rfl, d, rfl, ?_, ?_, hz⟩⟩
  · unfold L
    linear_combination U * hv - R 1 0 * uv
  · unfold L
    linear_combination V * hv - R 1 1 * uv

theorem parameters (hr : IsFrame R) (ha : 0 < R 2 0) (hb : 0 < R 2 1)
    (hc : 0 ≤ R 2 2) : Nonempty (Parameters R) := by
  exact parameters_of_sq hr ha.le hb.le hc (by positivity)

namespace Parameters
variable (p : Parameters R)

theorem widthY :
    width R 1 = p.s * |p.D| + |p.c * p.D * p.U - p.L * p.V| + |p.c * p.D * p.V + p.L * p.U| := by
  rw [width, Fin.sum_univ_three, p.one, p.two, p.unused, abs_neg, abs_mul, abs_of_pos p.pos]
  ring

theorem widthZ (hr : IsFrame R) :
    width R 0 = p.s * |p.L| + |p.L * p.c * p.U + p.D * p.V| + |p.L * p.c * p.V - p.D * p.U| := by
  have one : |R 0 0| = |p.L * p.c * p.U + p.D * p.V| := by
    rw [← hr.minor (i := 2) (k := 1) (j := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      p.second, p.unused, p.third, p.two]
    rw [← abs_neg (p.L * p.c * p.U + p.D * p.V)]
    congr 1
    linear_combination -p.D * p.V * p.cs.unit
  have two : |R 0 1| = |p.L * p.c * p.V - p.D * p.U| := by
    rw [← hr.minor (i := 2) (k := 1) (j := 0) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      p.first, p.unused, p.third, p.one]
    congr 1
    linear_combination -p.D * p.U * p.cs.unit
  rw [width, Fin.sum_univ_three, one, two, p.height]
  ring

end Parameters
end

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
