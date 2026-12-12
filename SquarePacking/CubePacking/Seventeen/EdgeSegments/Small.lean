module

public import SquarePacking.CubePacking.Seventeen.EdgeSegments.Bound

/-! # The edge segments when the smaller transverse coordinate is below 2/5 -/

@[expose] public section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.EdgeSegments

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

variable {R : Mat} {u y z p q t : ℝ}

private theorem cancellation {a b c : ℝ} {f : Bool} (ha : 0 ≤ signOf f * a)
    (hb : signOf f * b ≤ 0) (h₁ : |a + c| ≤ 1 / 2) (h₂ : |b + c| ≤ 1 / 2) :
    |a + b + c| ≤ 1 / 2 := by
  rw [abs_le] at h₁ h₂ ⊢
  cases f <;> norm_num [signOf] at ha hb <;> constructor <;> linarith

theorem small [EdgeSegments.Cover] (h : Evidence R u y z)
    (shift : (437 / 1000 : ℝ) ^ 2 < (y - 1 / 2) ^ 2 + (z - 3 / 5) ^ 2)
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 10)) (hq : q ∈ Set.Icc (0 : ℝ) (1 / 10))
    (ht : |t| ≤ 93 / 500) : Inside R (u - p) (y - 1 / 2 - q) (z - t) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,g⟩ := h.centre
  have hu : 0 ≤ u := by linarith
  have hy : 17 / 50 ≤ y := by linarith
  have hy' : y ≤ 2 / 5 := by linarith
  have hz : z ≤ cap y := by
    unfold cap
    by_contra! hn
    have hl := pow_le_pow_left₀ (show 0 ≤ 3 / 5 - z by linarith)
      (sub_le_sub_left hn.le (3 / 5)) 2
    nlinarith only [shift, hl, hy, hy', mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')]
  have h₁ : 0 ≤ u - p := by linarith only [a, hp.2]
  have h₂ : y - 1 / 2 - q ≤ 0 := by linarith only [hy', hq.1]
  have h₃ : |z - t| ≤ z + 93 / 500 := by
    rw [abs_le] at ht ⊢
    constructor <;> linarith
  obtain ⟨l, f, x, w, m⟩ := h.signs
  intro i
  by_cases ne : l = i
  · subst i
    have hs := sq_within (x := z - t) (r := 19 / 50)
      (by linarith [(abs_le.mp h₃).1]) (by linarith [(abs_le.mp h₃).2])
    have hd := sq_within (x := y - 1 / 2 - q) (r := 13 / 50)
      (by linarith [hq.2]) (by linarith)
    apply cancellation (f := f)
    · rw [← mul_assoc]
      exact mul_nonneg x.le h₁
    · rw [← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos w.le h₂
    · have a := inside_disk_393 h.frame (u := u - p) (v := 0) (w := z - t)
        (by rw [abs_of_nonneg h₁]; exact (sub_le_self _ hp.1).trans h.wall) (by linarith) l
      simpa only [mul_zero, add_zero] using a
    · have a := inside_ball h.frame (u := 0) (v := y - 1 / 2 - q) (w := z - t)
        (by linarith) l
      simpa only [mul_zero, zero_add] using a
  have hl : 1 / 2 < col R l u y z := by
    apply m.trans_le
    unfold col total
    apply add_le_add_left
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    have bound (a : ℝ) : signOf f * a ≤ |a| := by
      cases f
      · simpa [signOf] using neg_le_abs a
      · simpa [signOf] using le_abs_self a
    exact add_le_add (mul_le_mul_of_nonneg_right (bound _) hu)
      (mul_le_mul_of_nonneg_right (bound _) (by linarith))
  have hb := other_column h hz ne (right_ne_zero_of_mul x.ne') hl
  apply (abs_add_le _ _).trans
  apply le_trans _ hb
  unfold col total
  rw [abs_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _))
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonpos h₂]
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ hp.1) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (by linarith only [hq.2]) (abs_nonneg _))

end

end SquarePacking.CubePacking.Seventeen.EdgeSegments
