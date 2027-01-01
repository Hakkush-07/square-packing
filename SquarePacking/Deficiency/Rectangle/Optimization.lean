module

public import SquarePacking.Deficiency.Rectangle.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Optimizing the loss of two ends

The difference from the optimum factors into a square and a positive
factor. Thus the tenth-root rounding error enters twice. Rounding the
band width costs at most two additional tiles per end in this estimate.
-/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.Deficiency.Rectangle.Band

def psi (r : ℝ) : ℝ := 2 * (2 * Real.sqrt 2 / r + 4 * r ^ 3)

theorem rho_four : rho ^ 4 = Real.sqrt 2 / 6 := by
  apply (sq_eq_sq₀ (pow_nonneg rho_pos.le _) (by positivity)).mp
  rw [← pow_mul, rho, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 18),
    show (-(1 / 8) : ℝ) * ↑(4 * 2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
    div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem kappa_eq : kappa = 32 * rho ^ 3 := by
  rw [rho, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 18),
    show (-(1 / 8) : ℝ) * ↑(3 : ℕ) = -(3 / 8) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 18), kappa, div_eq_mul_inv]

/-- The exact error at any positive scale. -/
theorem psi_gap {r : ℝ} (hr : 0 < r) :
    psi r - kappa = 8 * (r - rho) ^ 2 / r * (r ^ 2 + 2 * rho * r + 3 * rho ^ 2) := by
  rw [psi, kappa_eq, show Real.sqrt 2 = 6 * rho ^ 4 by linarith only [rho_four]]
  field_simp
  ring

theorem psi_minimum : IsLeast (psi '' Set.Ioi 0) kappa := by
  refine ⟨⟨rho, rho_pos, sub_eq_zero.mp ?_⟩, ?_⟩
  · simp [psi_gap rho_pos]
  · rintro _ ⟨r, hr, rfl⟩
    change 0 < r at hr
    have hp := rho_pos
    rw [← sub_nonneg, psi_gap hr]
    positivity

private theorem rounded_leading :
    ∃ D > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      psi (ratio k) * (k : ℝ) ^ (3 / 8 : ℝ) ≤
        kappa * (k : ℝ) ^ (3 / 8 : ℝ) + D * (k : ℝ) ^ (7 / 20 : ℝ) := by
  obtain ⟨A, ha, bounds⟩ := ratio_error
  let B := 8 / rho * ((rho + 1) ^ 2 + 2 * rho * (rho + 1) + 3 * rho ^ 2)
  have pos := rho_pos
  have pb : 0 < B := by unfold B; positivity
  refine ⟨B * A ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ratio_limit.eventually (gt_mem_nhds (lt_add_one rho))]
    with k hk high
  obtain ⟨low, small⟩ := bounds hk
  have pr := pos.trans_le low
  have gap : psi (ratio k) - kappa ≤ B * (A / (k : ℝ) ^ (1 / 80 : ℝ)) ^ 2 := by
    rw [psi_gap pr]
    calc
      _ = 8 / ratio k * (ratio k ^ 2 + 2 * rho * ratio k + 3 * rho ^ 2) *
          (ratio k - rho) ^ 2 := by ring
      _ ≤ _ := by
        have nonneg := sub_nonneg.mpr low
        unfold B
        gcongr
  have pk : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ex : (k : ℝ) ^ (3 / 8 : ℝ) / ((k : ℝ) ^ (1 / 80 : ℝ)) ^ 2 =
      (k : ℝ) ^ (7 / 20 : ℝ) := by
    rw [← Real.rpow_mul_natCast pk.le, ← Real.rpow_sub pk]
    norm_num
  rw [← sub_le_iff_le_add', ← sub_mul]
  refine (mul_le_mul_of_nonneg_right gap (by positivity)).trans_eq ?_
  rw [← ex, div_pow]
  ring

private theorem width_price {k h : ℝ} (pk : 0 < k) (hh : 1 ≤ h) :
    let p := (⌈h * Real.sqrt (k / 2)⌉₊ : ℝ)
    k / p + 2 * p / h ^ 2 ≤ 4 * Real.sqrt (k / 2) / h + 2 := by
  intro p
  let x := Real.sqrt (k / 2)
  have hp := zero_lt_one.trans_le hh
  have px : 0 < x := by unfold x; positivity
  have low : h * x ≤ p := Nat.le_ceil _
  have high : p ≤ h * x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have eq : k = 2 * x ^ 2 := by
    unfold x
    rw [Real.sq_sqrt (by positivity)]
    ring
  calc
    _ ≤ k / (h * x) + 2 * (h * x + 1) / h ^ 2 := by gcongr
    _ = 4 * x / h + 2 / h ^ 2 := by
      rw [eq]
      field_simp
      ring
    _ ≤ 4 * x / h + 2 :=
      add_le_add_right (div_le_self (by norm_num) (one_le_pow₀ hh)) _

private theorem scaled_price {k : ℕ} (hk : 0 < k) :
    2 * (4 * Real.sqrt ((k : ℝ) / 2) / scale k + 4 * scale k ^ 3) =
      psi (ratio k) * (k : ℝ) ^ (3 / 8 : ℝ) := by
  have pk : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs := zero_lt_one.trans_le (one_le_scale hk)
  have pr : 0 < ratio k := by unfold ratio; positivity
  have cube : ((k : ℝ) ^ (1 / 8 : ℝ)) ^ 3 = (k : ℝ) ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_mul_natCast pk.le]
    norm_num
  have root : Real.sqrt k = (k : ℝ) ^ (3 / 8 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add pk]
    norm_num
  rw [Real.sqrt_div pk.le, root, scale_eq hk, mul_pow, cube, psi]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem remainder_scale {k : ℕ} (hk : 0 < k) (hr : ratio k ≤ rho + 1) :
    scale k ^ (14 / 5 : ℝ) ≤ (rho + 1) ^ (14 / 5 : ℝ) * (k : ℝ) ^ (7 / 20 : ℝ) := by
  have hs := zero_lt_one.trans_le (one_le_scale hk)
  calc
    _ ≤ ((rho + 1) * (k : ℝ) ^ (1 / 8 : ℝ)) ^ (14 / 5 : ℝ) := by
      apply Real.rpow_le_rpow hs.le _ (by norm_num)
      rw [scale_eq hk]
      gcongr
    _ = _ := by
      have pos := rho_pos
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num

/-- Optimize twice the per-end estimate, including both ceilings. -/
theorem two_ends_upper {C : ℝ} (hc : 0 ≤ C) :
    ∃ E > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      2 * ((k : ℝ) / width k + 2 * (width k : ℝ) / scale k ^ 2 + 4 * scale k ^ 3 +
        C * scale k ^ (14 / 5 : ℝ)) ≤
      kappa * (k : ℝ) ^ (3 / 8 : ℝ) + E * (k : ℝ) ^ (7 / 20 : ℝ) := by
  obtain ⟨D, hd, bound⟩ := rounded_leading
  have pos := rho_pos
  refine ⟨D + 4 + 2 * C * (rho + 1) ^ (14 / 5 : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, bound,
    ratio_limit.eventually (gt_mem_nhds (lt_add_one rho))] with k hk lead high
  have price : (k : ℝ) / width k + 2 * (width k : ℝ) / scale k ^ 2 ≤
      4 * Real.sqrt ((k : ℝ) / 2) / scale k + 2 :=
    width_price (Nat.cast_pos.mpr hk) (one_le_scale hk)
  have one : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have err := mul_le_mul_of_nonneg_left (remainder_scale hk high.le) hc
  linarith only [price, scaled_price hk, lead, err, Real.one_le_rpow one
    (by norm_num : (0 : ℝ) ≤ 7 / 20)]

end SquarePacking.Deficiency.Rectangle.Band
