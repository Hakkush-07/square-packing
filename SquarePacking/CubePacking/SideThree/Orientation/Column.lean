module

public import SquarePacking.CubePacking.SideThree.Orientation.Sound

/-! # Reducing the orientation to one column

For the two violated columns write p and q for their vertical entries and
s² = p²+q². The other column has absolute entries a s, b s, c. Only the
difference h = ||p|-|q|| / s is needed in addition to b and c.
-/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.Orientation

open TwentyTwo

private theorem diff_bound (u v p q : ℝ) :
    |u*q - v*p| * (|p| + |q|) ≤
    (p^2 + q^2) * (|u| + |v|) + |u*p + v*q| * |(|p| - |q|)| := by
  have plus : |u*q - v*p| * |p + q| ≤
      (p^2 + q^2) * (|u| + |v|) + |u*p + v*q| * |p - q| := by
    rw [← abs_mul, show (u*q - v*p) * (p + q) =
      (p^2 + q^2) * (u-v) - (u*p + v*q) * (p - q) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul, abs_of_nonneg (show 0 ≤ p^2 + q^2 by positivity), abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity)) le_rfl
  have minus : |u*q - v*p| * |p - q| ≤
      (p^2 + q^2) * (|u| + |v|) + |u*p + v*q| * |p + q| := by
    rw [← abs_mul, show (u*q - v*p) * (p - q) =
      (u*p + v*q) * (p + q) - (p^2 + q^2) * (u+v) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ p^2 + q^2 by positivity), add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)) le_rfl
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hp, abs_of_nonneg hq]
    rwa [abs_of_nonneg (add_nonneg hp hq)] at plus
  · rw [abs_of_nonneg hp, abs_of_nonpos hq, ← sub_eq_add_neg, sub_neg_eq_add]
    rwa [abs_of_nonneg (sub_nonneg.mpr (hq.trans hp))] at minus
  · rw [abs_of_nonpos hp, abs_of_nonneg hq, neg_add_eq_sub, neg_sub_left, abs_neg, add_comm q p]
    rwa [abs_of_nonpos (sub_nonpos.mpr (hp.trans hq)), neg_sub] at minus
  · rw [abs_of_nonpos hp, abs_of_nonpos hq, ← neg_add, neg_sub_neg, abs_sub_comm q p]
    rwa [abs_of_nonpos (add_nonpos hp hq)] at plus

/-- A lower bound on the sum of the two normalized vertical components. -/
private theorem span_le {p q s L h : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : s ^ 2 = p ^ 2 + q ^ 2) (hl : L * s = p + q) (hd : h * s = |p - q|) :
    1414 / 1000 - 415 / 1000 * h ^ 2 ≤ L := by
  have h₁ : 1 ≤ L := by
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [hl, one_mul]
    exact (sq_le_sq₀ hs.le (add_nonneg hp hq)).mp (by nlinarith only [he, mul_nonneg hp hq])
  have h₂ : L ^ 2 + h ^ 2 = 2 := by
    apply mul_right_cancel₀ (sq_pos_of_pos hs).ne'
    rw [add_mul, ← mul_pow, ← mul_pow, hl, hd, sq_abs]
    linarith only [he]
  have h₃ : L ≤ 1415 / 1000 := by
    nlinarith only [h₂, sq_nonneg h, sq_nonneg (L - 1415 / 1000)]
  nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₃), h₃]

/-- All the information about an orthogonal frame needed by the certificate. -/
theorem from_column [Orientation.Cover] {X Y c w p q t y : ℝ} {same : Bool}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hcol : X ^ 2 + Y ^ 2 + c ^ 2 = 1)
    (hrow : p ^ 2 + q ^ 2 + c ^ 2 = 1) (hwidth : 1 ≤ X ^ 2 + w ^ 2)
    (hd : Y * (p + q) ≤ (p ^ 2 + q ^ 2) * w + X * c * |p - q|)
    (ht : 1 / 5 ≤ t) (wall : t ≤ 1 - (X + w) / 2) (hy : 37 / 100 ≤ y) (hy' : y ≤ 3 / 5)
    (miss : (p + q) / 2 - p * q < X * (3 / 5 - y) +
      (if same then Y * (t - 1 / 10) else -(Y / 10))) : Safe X Y c t y same := by
  let s := Real.sqrt (p^2 + q^2)
  have he : s^2 = p^2 + q^2 := Real.sq_sqrt (by positivity)
  have hs : 0 < s := by
    by_contra! hz
    have ez := le_antisymm hz (Real.sqrt_nonneg _)
    rw [ez] at he
    have h₁ : X = 0 := by nlinarith only [hcol, hrow, he, sq_nonneg Y]
    have h₂ : Y = 0 := by nlinarith only [hcol, hrow, he, sq_nonneg X]
    rw [h₁, h₂] at miss
    cases same <;> simp at miss <;> nlinarith only [miss, he, hp, hq, sq_nonneg (p - q)]
  let a := X/s
  let b := Y/s
  let h := |p - q|/s
  let L := (p + q)/s
  have ha : a*s = X := div_mul_cancel₀ _ hs.ne'
  have hb : b*s = Y := div_mul_cancel₀ _ hs.ne'
  have hh : h*s = |p - q| := div_mul_cancel₀ _ hs.ne'
  have hl : L*s = p + q := div_mul_cancel₀ _ hs.ne'
  have span := span_le hs hp hq he hl hh
  have lower : 0 ≤ h := by unfold h; positivity
  have upper : h ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [hh, one_mul]
    apply (sq_le_sq₀ (abs_nonneg _) hs.le).mp
    rw [sq_abs]
    nlinarith only [he, mul_nonneg hp hq]
  have ht' : t ≤ 1 / 2 := by
    have h₁ : 1 ≤ X + w := by
      apply (sq_le_sq₀ zero_le_one (add_nonneg hX hw)).mp
      nlinarith only [hwidth, mul_nonneg hX hw]
    linarith only [h₁, wall]
  rw [← ha, ← hb]
  apply Failure.safe (h := h) (w := w)
  refine ⟨by unfold a; positivity, by unfold b; positivity, hc, hs.le, lower, hw,
    ?_, by linarith only [he, hrow], upper, by rwa [ha], ?_, ht, ht', by rwa [ha], hy, hy', ?_⟩
  · apply mul_right_cancel₀ (sq_pos_of_pos hs).ne'
    rw [add_mul, ← mul_pow, ← mul_pow, ha, hb]
    linarith only [he, hcol, hrow]
  · have h₁ := mul_le_mul_of_nonneg_left span (show 0 ≤ b by unfold b; positivity)
    suffices b * L - a * c * h ≤ w by linarith only [this, h₁]
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hs)).mp
    rw [show (b * L - a * c * h) * s ^ 2 = b*s * (L*s) - a*s*c*(h*s) by ring, ha, hb, hl, hh]
    rw [he]
    linarith only [hd]
  · have m : (1 - h^2) * s^2 = 2*p * q := by
      rw [sub_mul, ← mul_pow, hh, sq_abs]
      linarith only [he]
    apply (mul_lt_mul_iff_left₀ hs).mp
    have hm := mul_le_mul_of_nonneg_right span hs.le
    rw [hl] at hm
    rw [← ha, ← hb] at miss
    cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at miss ⊢ <;>
      linarith only [miss, m, hm]

theorem width_constraint {R : Mat} (hr : IsFrame R) {j k l : Axis}
    (hjk : j ≠ k) (hkl : k ≠ l) (hlj : l ≠ j) :
    |R 1 l| * (|R 2 j| + |R 2 k|) ≤
    (|R 2 j| ^ 2 + |R 2 k| ^ 2) * (|R 0 j| + |R 0 k|) +
      |R 0 l| * |R 2 l| * |(|R 2 j| - |R 2 k|)| := by
  have h := diff_bound (R 0 j) (R 0 k) (R 2 j) (R 2 k)
  have hm := hr.minor (i := 0) (k := 2) (t := 1) (by decide) (by decide) (by decide) hjk hkl hlj
  have hd := hr.rows 0 2
  rw [sum_three hjk hkl hlj] at hd
  norm_num at hd
  rw [hm, show R 0 j * R 2 j + R 0 k * R 2 k = -(R 0 l * R 2 l) by linarith,
    abs_neg, abs_mul] at h
  simpa only [sq_abs] using h

end SquarePacking.CubePacking.Seventeen.Orientation
