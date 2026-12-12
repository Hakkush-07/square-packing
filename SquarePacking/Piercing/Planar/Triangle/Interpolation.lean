module

public import SquarePacking.Piercing.Planar.Triangle.Curves
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Interpolation for the planar triangle estimates

Use the same parameter to interpolate the area and squared excess length.
The only non-affine part of B is a negative multiple of the perspective
of a square. Along the isosceles boundary use J ∘ H instead.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Real

def mix (t a b : ℝ) := (1 - t) * a + t * b

variable {t a b x y h k : ℝ}

theorem mix_exists (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x = mix t a b := by
  rcases (ha.trans hb).eq_or_lt with e | lt
  · exact ⟨0, by simp, by simpa [mix] using (ha.antisymm (hb.trans_eq e.symm)).symm⟩
  have pos := sub_pos.mpr lt
  refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr ha) pos.le,
    (div_le_one pos).mpr (by linarith)⟩, ?_⟩
  unfold mix
  field_simp
  ring

@[simp] theorem mix_same (t a : ℝ) : mix t a a = a := by unfold mix; ring

theorem mix_mono (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : a ≤ x) (hb : b ≤ y) :
    mix t a b ≤ mix t x y :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

theorem mix_gt (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : k < a) (hb : k < b) :
    k < mix t a b := by
  have h := mix_mono ht (min_le_left a b) (min_le_right a b)
  rw [mix_same] at h
  exact (lt_min ha hb).trans_le h

theorem mix_nonneg (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix t a b := (mix_same t 0).ge.trans (mix_mono ht ha hb)

private theorem square_mix (ht : t ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    mix t a b ^ 2 ≤ mix t (a ^ 2) (b ^ 2) := by
  unfold mix
  linarith only [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (a - b))]

private theorem sqrt_mix (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mix t (√a) (√b) ≤ √(mix t a b) := by
  apply (le_sqrt (mix_nonneg ht (sqrt_nonneg _) (sqrt_nonneg _)) (mix_nonneg ht ha hb)).mpr
  simpa only [sq_sqrt ha, sq_sqrt hb] using square_mix ht (√a) (√b)

theorem B_mix (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℝ) :
    mix t (B x a) (B y b) ≤ B (mix t x y) (mix t a b) := by
  have pos := mix_nonneg ht hx hy
  have aux : mix t a b ^ 2 / (1 + mix t x y) ≤ mix t (a ^ 2 / (1 + x)) (b ^ 2 / (1 + y)) := by
    conv_rhs => unfold mix
    field_simp
    unfold mix
    linarith only [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
      (sq_nonneg (a * (1 + y) - b * (1 + x)))]
  have q := div_le_div_of_nonneg_right aux pi_pos.le
  unfold B mix
  unfold mix at q
  linear_combination 8 * q

theorem F_mix (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F (mix t a b) ≤ mix t (F a) (F b) := by
  have hs := sqrt_mix ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb)
  rw [show mix t (2 * a) (2 * b) = 2 * mix t a b by unfold mix; ring] at hs
  unfold F
  refine le_trans (pow_le_pow_left₀ (le_max_right ..) ?_ 2) (square_mix ht _ _)
  refine max_le (le_trans ?_ (mix_mono ht (le_max_left ..) (le_max_left ..)))
    (mix_nonneg ht (le_max_right ..) (le_max_right ..))
  unfold mix at *
  linarith only [hs]

theorem H_mix (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : mix t (H x) (H y) ≤ H (mix t x y) := by
  have lo := mix_nonneg ht hx.1 hy.1
  have hi := (mix_mono ht hx.2 hy.2).trans_eq (mix_same _ _)
  refine le_of_sq_le_sq ((square_mix ht _ _).trans ?_) (H_pos lo hi).le
  rw [H_sq lo hi, H_sq hx.1 hx.2, H_sq hy.1 hy.2]
  have h := square_mix ht x y
  unfold mix at *
  linarith only [h]

theorem J_H_mix (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    mix t (J (H x)) (J (H y)) ≤ J (H (mix t x y)) := by
  have hm := H_mix ht hx hy
  have fm : F (H (mix t x y)) ≤ F (mix t (H x) (H y)) := by
    unfold F
    apply pow_le_pow_left₀ (le_max_right ..) _ 2
    exact max_le_max (sub_le_sub_left
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm (by norm_num))) _) le_rfl
  have hf := fm.trans (F_mix ht (H_pos hx.1 hx.2).le (H_pos hy.1 hy.2).le)
  unfold J mix
  unfold mix at hm hf
  linarith only [hm, hf]

theorem lower_between (hx : 0 ≤ x) (ha : k < lower x a) (hb : k < lower x b)
    (h₁ : a ≤ h) (h₂ : h ≤ b) : k < lower x h := by
  obtain ⟨t, ht, rfl⟩ := mix_exists h₁ h₂
  have hB := B_mix ht hx hx a b
  rw [mix_same] at hB
  have h := mix_gt ht ha hb
  unfold lower at *
  unfold mix at h hB ⊢
  linarith only [hB, h]

theorem upper_between (hx : 0 ≤ x) (ha : 0 ≤ a) (hl : k < upperBranch x a)
    (hr : k < upperBranch x b) (h₁ : a ≤ h) (h₂ : h ≤ b) : k < upperBranch x h := by
  obtain ⟨t, ht, rfl⟩ := mix_exists h₁ h₂
  have hB := B_mix ht hx hx a b
  rw [mix_same] at hB
  have hf := F_mix ht ha (ha.trans (h₁.trans h₂))
  have h := mix_gt ht hl hr
  unfold upperBranch at *
  unfold mix at h hB hf ⊢
  linarith only [hB, hf, h]

end SquarePacking.Piercing.Planar
