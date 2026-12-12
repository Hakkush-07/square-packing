module

public import SquarePacking.Piercing.Planar.Charge.Threshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A negative charge on the middle side forces small area

Writing x for the cotangent at the middle side b, Heron's identity gives
A(1+x²) ≤ b²x. A negative charge gives an upper bound u for x below one.
The estimate b ≤ 1 + (b²−1)/2 reduces the final bound to a cubic in b²−1
with positive coefficients.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

variable {a b c t p A x u : ℝ}

theorem height_le_of_charge_neg (h : charge t p < 0) :
    1 < t ∧ t ≤ 1.2 ∧ 2 * p ≤ 0.472 - (t ^ 2 - 1) / (4 * 0.472) := by
  have ht : 1 < t ∧ t ≤ 1.2 := by
    by_contra h'
    simp [charge, h'] at h
  have hd : depth t p ≤ 0.472 := by
    unfold charge at h
    split_ifs at h <;> first | assumption | norm_num at h
  have hp : p ≤ 0.472 / 2 - (t ^ 2 - 1) / (8 * 0.472) :=
    le_of_not_gt fun hp => hd.not_gt (lt_depth ht.1 (by norm_num) hp)
  refine ⟨ht.1, ht.2, ?_⟩
  norm_num at hp ⊢
  linarith only [hp]

/-- A shortest side cannot have a negative charge. -/
theorem shortest_charge_nonneg (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hA : 0 < A) (h : Heron a b c A) : 0 ≤ charge a (sideHeight a b c A) := by
  by_contra! hneg
  obtain ⟨ht, _, hh⟩ := height_le_of_charge_neg hneg
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h₁ : 2 * A ≤ b ^ 2 + c ^ 2 - a ^ 2 := by
    linarith only [h.rotate.area_le hb hc, pow_le_pow_left₀ ha hab 2,
      mul_le_mul_of_nonneg_right hbc hc]
  have h₂ : 1 / 2 < 2 * sideHeight a b c A := by
    unfold sideHeight
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₁ ha, mul_lt_mul_of_pos_right ht hA]
  norm_num at hh
  nlinarith only [ht, hh, h₂]

private theorem middle_area (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hA : 0 < A) (h : Heron a c b A) (hx : 4 * A * x = a ^ 2 + c ^ 2 - b ^ 2) :
    A * (1 + x ^ 2) ≤ b ^ 2 * x := by
  have h₁ := sub_nonpos.mpr (pow_le_pow_left₀ ha hab 2)
  have h₂ := sub_nonneg.mpr (pow_le_pow_left₀ (ha.trans hab) hbc 2)
  unfold Heron at h
  apply (mul_le_mul_iff_right₀ (show 0 < 4 * A by positivity)).mp
  linarith only [h, congrArg (fun z : ℝ => z ^ 2) hx, congrArg (fun z : ℝ => z * b ^ 2) hx,
    mul_nonpos_of_nonpos_of_nonneg h₁ h₂]

private theorem ratio_poly {y v : ℝ} (hy : 0 ≤ y) (hv : v = 0.472 - y / (4 * 0.472)) :
    (1 + y) * (1 + y / 2) * v < 0.39 * (1 + y + v ^ 2) := by
  apply sub_pos.mp
  rw [hv]
  ring_nf
  positivity

private theorem ratio_lt (hb : 1 < b) (hu : 0 ≤ u)
    (hu' : b * u = 0.472 - (b ^ 2 - 1) / (4 * 0.472)) :
    b ^ 2 * u / (1 + u ^ 2) < 0.39 := by
  have hb₀ := zero_lt_one.trans hb
  have hh := ratio_poly (by nlinarith only [hb]) hu'
  have h : b ≤ 1 + (b ^ 2 - 1) / 2 := by linarith only [sq_nonneg (b - 1)]
  rw [div_lt_iff₀ (by positivity)]
  apply (mul_lt_mul_iff_right₀ (show 0 < b ^ 2 by positivity)).mp
  linarith only [hh, mul_le_mul_of_nonneg_left h (show 0 ≤ b ^ 2 * (b * u) by positivity)]

private theorem ratio_mono (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u ≤ 1) :
    x / (1 + x ^ 2) ≤ u / (1 + u ^ 2) := by
  have h : x * u ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hu hx, hxu, hu]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr h)]

/-- In particular this applies whenever two sides carry negative charges,
since a shortest side has nonnegative charge. -/
theorem area_lt_of_middle_negative (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hA : 0 < A) (h : Heron a b c A) (hneg : charge b (sideHeight b a c A) < 0) :
    A < 0.39 := by
  obtain ⟨hb, _, hh⟩ := height_le_of_charge_neg hneg
  have hb₀ := zero_lt_one.trans hb
  let x := (a ^ 2 + c ^ 2 - b ^ 2) / (4 * A)
  let u := (0.472 - (b ^ 2 - 1) / (4 * 0.472)) / b
  have hx : 0 ≤ x := div_nonneg (by
    linarith only [sq_nonneg a, pow_le_pow_left₀ hb₀.le hbc 2]) (by positivity)
  have hx' : 4 * A * x = a ^ 2 + c ^ 2 - b ^ 2 := by unfold x; field_simp
  have hu' : b * u = 0.472 - (b ^ 2 - 1) / (4 * 0.472) := by unfold u; field_simp
  have hxu : x ≤ u := by
    apply (mul_le_mul_iff_right₀ hb₀).mp
    rw [hu', show b * x = 2 * sideHeight b a c A by unfold x sideHeight; ring]
    exact hh
  have hu := hx.trans hxu
  have hu₁ : u ≤ 1 := by
    norm_num at hu'
    nlinarith only [hu', hb, mul_le_mul_of_nonneg_right hb.le hu]
  calc
    A ≤ b ^ 2 * x / (1 + x ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr (middle_area ha hab hbc hA h.swap_last hx')
    _ ≤ b ^ 2 * u / (1 + u ^ 2) := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ratio_mono hx hxu hu₁) (sq_nonneg b)
    _ < 0.39 := ratio_lt hb hu hu'

theorem charge_sum_lower_bound (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hA : 0 < A) (h : Heron a b c A) : -2 / 80 ≤ triangleCharge a b c A := by
  unfold triangleCharge
  linarith only [shortest_charge_nonneg ha hab hbc hA h,
    (charge_bounds b (sideHeight b a c A)).1, (charge_bounds c (sideHeight c a b A)).1]

theorem charge_sum_lower_bound_of_area (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hA : 0 < A) (h : Heron a b c A) (hl : 0.39 ≤ A) :
    -1 / 80 ≤ triangleCharge a b c A := by
  have hb : 0 ≤ charge b (sideHeight b a c A) :=
    le_of_not_gt fun hneg => hl.not_gt (area_lt_of_middle_negative ha hab hbc hA h hneg)
  unfold triangleCharge
  linarith only [shortest_charge_nonneg ha hab hbc hA h, hb,
    (charge_bounds c (sideHeight c a b A)).1]

end SquarePacking.Piercing.Planar
