module

public import SquarePacking.Piercing.Planar.Triangle.Interpolation
public import SquarePacking.Piercing.Planar.Triangle.Minorants
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lower branch of the triangle table

The difference B − G is jointly concave. Interpolate first along each
affine boundary of a row, then between its two areas at fixed x.
-/

@[expose] public section
noncomputable section

open Real Set
namespace SquarePacking.Piercing.Planar

variable {x y t a b A k : ℝ}

theorem lower_mix (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    mix t (lower x a) (lower y b) ≤ lower (mix t x y) (mix t a b) := by
  have hB := B_mix ht hx.1 hy.1 a b
  have hG := G_convex.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hG
  unfold lower mix
  unfold mix at hB
  linarith only [hB, hG]

private theorem row (p q : ℝ) (hx : a ≤ x) (hx' : x ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h₁ : k < lower a (p + q * a)) (h₂ : k < lower b (p + q * b)) :
    k < lower x (p + q * x) := by
  have ha' := hx.trans (hx'.trans hb)
  have hb' := (ha.trans hx).trans hx'
  obtain ⟨t, ht, rfl⟩ := mix_exists hx hx'
  have h := (mix_gt ht h₁ h₂).trans_le (lower_mix ht ⟨ha, ha'⟩ ⟨hb', hb⟩ _ _)
  rw [show mix t (p + q * a) (p + q * b) = p + q * mix t a b by unfold mix; ring] at h
  exact h

private theorem constant_row (hx : a ≤ x) (hx' : x ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h₁ : k < lower a A) (h₂ : k < lower b A) : k < lower x A := by
  simpa using row A 0 hx hx' ha hb (by simpa using h₁) (by simpa using h₂)

/-- After multiplying through by π only rational arithmetic remains. -/
private theorem endpoint {z : ℝ} (hg : G x ≤ z)
    (h : k + z - (A + 2) ≤ 0 ∧
      (k + z - (A + 2)) * 3.14159 < (3 - x) / 2 - 8 * A ^ 2 / (1 + x) - 6) :
    k < lower x A := by
  have hπ : 3.14159 ≤ π := by linarith only [pi_gt_d6]
  have hB := (mul_le_mul_of_nonpos_left hπ h.1).trans_lt h.2
  rw [← lt_div_iff₀ pi_pos, sub_div, show (6 : ℝ) / π = 2 * (3 / π) by ring] at hB
  rw [lower, B, g_one]
  linarith only [hB, hg]

private theorem zero_upper : G 0 ≤ 0.0451 := by
  rw [G_zero, g_one]
  field_simp
  linarith only [pi_lt_d4]

private theorem row_E (hx : 0 ≤ x) (hx' : x ≤ 1) : 0.593 < lower x (E x) := by
  apply row 0.10 0.25 hx hx' le_rfl le_rfl
  · exact endpoint zero_upper (by norm_num)
  · exact endpoint G_one.le (by norm_num)

private theorem row_D (hx : 0 ≤ x) (hx' : x ≤ 1) : 0.580 < lower x (D x) := by
  have mid : 0.580 < lower 0.5 0.45 := endpoint G_half.le (by norm_num)
  unfold D
  rcases le_total x 0.5 with h | h
  · rw [min_eq_left (by linarith)]
    apply row 0.31 0.28 hx h le_rfl (by norm_num)
    · exact endpoint zero_upper (by norm_num)
    · norm_num at mid ⊢
      exact mid
  · rw [min_eq_right (by linarith)]
    exact constant_row h hx' (by norm_num) le_rfl mid (endpoint G_one.le (by norm_num))

/-- Between E and D the lower branch absorbs a single negative charge. -/
theorem lower_single (hx : 0 ≤ x) (hx' : x ≤ 1) (h₁ : E x ≤ A) (h₂ : A ≤ D x) :
    0.580 < lower x A :=
  lower_between hx (lt_trans (by norm_num) (row_E hx hx')) (row_D hx hx') h₁ h₂

/-- The part of the double-charge range with squared excess at most 1/4. -/
theorem lower_double_left (hx : 0 ≤ x) (hx' : x ≤ 0.25)
    (h₁ : E x ≤ A) (h₂ : A ≤ 0.29 + 0.30 * x) : 0.593 < lower x A := by
  refine lower_between hx (row_E hx (by linarith)) ?_ h₁ h₂
  apply row 0.29 0.30 hx hx' le_rfl (by norm_num)
  · exact endpoint zero_upper (by norm_num)
  · exact endpoint G_quarter.le (by norm_num)

/-- For larger excess the full double-charge range ends at area 0.39. -/
theorem lower_double_right (hx : 0.25 ≤ x) (hx' : x ≤ 1)
    (h₁ : E x ≤ A) (h₂ : A ≤ 0.39) : 0.593 < lower x A := by
  have hx₀ : 0 ≤ x := by linarith
  refine lower_between hx₀ (row_E hx₀ hx') ?_ h₁ h₂
  exact constant_row hx hx' (by norm_num) le_rfl
    (endpoint G_quarter.le (by norm_num)) (endpoint G_one.le (by norm_num))

end SquarePacking.Piercing.Planar
