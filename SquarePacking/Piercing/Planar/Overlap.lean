module

public import SquarePacking.Piercing.Planar.Overlap.Shape
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact segment overlap in the plane

For a long segment only the middle part of a quarter turn contributes.
At its first contributing angle the projected lengths are 1 and √(t² - 1).
-/

@[expose] public section
noncomputable section

open Real Set intervalIntegral
namespace SquarePacking.Piercing.Planar

private def primitive (t θ : ℝ) :=
  θ - t * sin θ + t * cos θ + (t * sin θ) ^ 2 / 2

private theorem active_integral {a b t : ℝ} (hab : a ≤ b)
    (h : ∀ θ ∈ Icc a b, t * cos θ ≤ 1 ∧ t * sin θ ≤ 1) :
    (∫ θ in a..b, overlap (t * cos θ) (t * sin θ)) = primitive t b - primitive t a := by
  apply integral_eq_sub_of_hasDerivAt _ (overlap_integrable ..)
  intro θ hθ
  rw [uIcc_of_le hab] at hθ
  obtain ⟨hc, hs⟩ := h θ hθ
  rw [overlap, max_eq_left (sub_nonneg.mpr hc), max_eq_left (sub_nonneg.mpr hs)]
  have s := (hasDerivAt_sin θ).const_mul t
  have c := (hasDerivAt_cos θ).const_mul t
  convert (((hasDerivAt_id' θ).sub s).add c).add ((s.pow 2).div_const 2) using 1
  · rfl
  norm_num
  ring

/-- Both projections are at most one throughout a quarter turn. -/
theorem g_short {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    g t = 1 - (4 * t - t ^ 2) / π := by
  have h (θ : ℝ) (_ : θ ∈ Icc 0 (π / 2)) : t * cos θ ≤ 1 ∧ t * sin θ ≤ 1 :=
    ⟨(mul_le_of_le_one_right ht (cos_le_one θ)).trans ht',
      (mul_le_of_le_one_right ht (sin_le_one θ)).trans ht'⟩
  rw [g, active_integral pi_div_two_pos.le h]
  simp only [primitive, sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero]
  field_simp
  ring

theorem g_zero : g 0 = 1 := by
  rw [g_short le_rfl zero_le_one]
  simp

theorem g_one : g 1 = 1 - 3 / π := by
  rw [g_short zero_le_one le_rfl]
  ring

private theorem middle_integral {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : a ≤ π / 4)
    (he : t * cos a = 1) :
    (∫ θ in (0 : ℝ)..π / 2, overlap (t * cos θ) (t * sin θ)) =
      primitive t (π / 2 - a) - primitive t a := by
  let b := π / 2 - a
  have hab : a ≤ b := by unfold b; linarith
  have hbπ : b ≤ π / 2 := sub_le_self _ ha
  have hb₀ := ha.trans hab
  have hs : t * sin b = 1 := by unfold b; rw [sin_pi_div_two_sub, he]
  have hc (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ π / 2) (hxy : x ≤ y) :
      t * cos y ≤ t * cos x :=
    mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi hx
      (by linarith [pi_pos]) hxy) ht
  have hd (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ π / 2) (hxy : x ≤ y) :
      t * sin x ≤ t * sin y :=
    mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
      ((neg_nonpos.mpr pi_div_two_pos.le).trans hx) hy hxy) ht
  have left : (∫ θ in (0 : ℝ)..a, overlap (t * cos θ) (t * sin θ)) = 0 := by
    refine (integral_congr (g := fun _ => (0 : ℝ)) ?_).trans integral_zero
    rw [uIcc_of_le ha]
    intro θ hθ
    have h := he.symm.trans_le (hc θ a hθ.1 (hab.trans hbπ) hθ.2)
    change overlap (t * cos θ) (t * sin θ) = 0
    rw [overlap, max_eq_right (sub_nonpos.mpr h), zero_mul]
  have right : (∫ θ in b..π / 2, overlap (t * cos θ) (t * sin θ)) = 0 := by
    refine (integral_congr (g := fun _ => (0 : ℝ)) ?_).trans integral_zero
    rw [uIcc_of_le hbπ]
    intro θ hθ
    have h := hs.symm.trans_le (hd b θ hb₀ hθ.2 hθ.1)
    change overlap (t * cos θ) (t * sin θ) = 0
    rw [overlap, max_eq_right (sub_nonpos.mpr h), mul_zero]
  rw [← integral_add_adjacent_intervals (overlap_integrable t 0 a)
    (overlap_integrable t a (π / 2)), left, zero_add,
    ← integral_add_adjacent_intervals (overlap_integrable t a b)
    (overlap_integrable t b (π / 2)), right, add_zero]
  apply active_integral hab
  intro θ hθ
  exact ⟨(hc a θ ha (hθ.2.trans hbπ) hθ.1).trans_eq he,
    (hd θ b (ha.trans hθ.1) hbπ hθ.2).trans_eq hs⟩

/-- At the first possible orientation the projected lengths are 1 and √(t²-1). -/
theorem g_long {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ √2) :
    π * (g t - g 1) = 1 - t ^ 2 + 4 * (√(t ^ 2 - 1) - arctan (√(t ^ 2 - 1))) := by
  let z := √(t ^ 2 - 1)
  let a := arctan z
  have ht₀ := zero_lt_one.trans_le ht
  have hz : z ^ 2 = t ^ 2 - 1 := sq_sqrt (by nlinarith)
  have hz₁ : z ≤ 1 := by
    apply sqrt_le_iff.mpr
    have h := pow_le_pow_left₀ ht₀.le ht' 2
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact ⟨zero_le_one, by linarith⟩
  have ha : 0 ≤ a := arctan_nonneg.mpr (sqrt_nonneg _)
  have hb : a ≤ π / 4 := (arctan_le_arctan_iff.mpr hz₁).trans_eq arctan_one
  have hroot : √(1 + z ^ 2) = t := by rw [hz, add_sub_cancel, sqrt_sq ht₀.le]
  have hcos : t * cos a = 1 := by
    rw [show a = arctan z from rfl, cos_arctan, hroot]
    field_simp
  have hsin : t * sin a = z := by
    rw [show a = arctan z from rfl, sin_arctan, hroot]
    field_simp
  change π * (g t - g 1) = 1 - t ^ 2 + 4 * (z - a)
  rw [g_one, g, middle_integral ht₀.le ha hb hcos, primitive, primitive,
    sin_pi_div_two_sub, cos_pi_div_two_sub, hsin, hcos, hz]
  field_simp
  ring

/-- Two points farther apart than a unit diagonal have zero overlap. -/
theorem g_eq_zero_of_sqrt_two_le {t : ℝ} (h : √2 ≤ t) : g t = 0 := by
  refine le_antisymm ((g_antitone h).trans_eq ?_) (g_nonneg t)
  have he := g_long (one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)) le_rfl
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) - 1 = 1 by norm_num,
    sqrt_one, arctan_one, g_one] at he
  field_simp at he
  apply mul_left_cancel₀ pi_ne_zero
  linarith

end SquarePacking.Piercing.Planar
