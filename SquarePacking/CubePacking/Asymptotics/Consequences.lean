module

public import SquarePacking.CubePacking.Asymptotics.ChordCount
public import SquarePacking.CubePacking.Asymptotics.CountingBounds
public import SquarePacking.HypercubePacking.Plane
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Linear deletion counts and comparison with the plane -/

public section
noncomputable section

open Filter Asymptotics

namespace SquarePacking.HypercubePacking

/-- The angular first-moment estimate in an integer box, applied to the actual
constant normal flux on each tile of a strict packing. -/
@[expose] def CubicAngularMoment (A : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (s : ℝ) (P : Packing 3 (Fin n) s), 0 ≤ s → s < k →
    ∑ i, (P.tile i).faceFlux (UnitCube.angularWeight 0) 0 ≤ A * k * ((k : ℝ) ^ 3 - n)

/-- The angular moment alone implies the linear lower bound for the deletion threshold. -/
theorem cStar_three_linear_of_angular_moment {A : ℝ} (hA : 0 < A) (moment : CubicAngularMoment A) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c * k ≤ (cStar 3 k : ℝ) := by
  have hc : 0 < 1 / (1 + 30 * A) := by positivity
  apply cStar_three_lower_of_strict_count (f := fun k => (k : ℝ)) hc
  filter_upwards [moment, eventually_ge_atTop 1] with k hm hk
  intro n s P hs hsk
  let D := (k : ℝ) ^ 3 - n
  have hD : 0 ≤ D := by
    have h := (P.card_le_volume hs).trans (pow_le_pow_left₀ hs hsk.le 3)
    simpa [D] using h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := P.chord_count_angularFlux hs hsk
  have h₂ := hm n s P hs hsk
  change _ ≤ D + _ at h₁
  change _ ≤ A * k * D at h₂
  have h : (k : ℝ) * k ≤ (k : ℝ) * ((1 + 30 * A) * D) := by
    linarith [mul_le_mul_of_nonneg_right hk' hD]
  have h' := le_of_mul_le_mul_left h (by linarith : (0 : ℝ) < k)
  change 1 / (1 + 30 * A) * (k : ℝ) ≤ D
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

/-- Lower and upper polynomial estimates give the difference of their exponents in
the cubic-to-planar ratio. Positivity of the denominator follows from one deletion. -/
theorem cStar_ratio_of_bounds {p q : ℝ}
    (lower : ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ p ≤ (cStar 3 k : ℝ))
    (upper : (fun k : ℕ => (SquarePacking.cStar k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ q)) :
    ∃ b > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      b * (k : ℝ) ^ (p - q) ≤ (cStar 3 k : ℝ) / (cStar 2 k : ℝ) := by
  obtain ⟨c, hc, hl⟩ := lower
  obtain ⟨C, hC, hu⟩ := isBigO_iff'.mp upper
  refine ⟨c / C, div_pos hc hC, ?_⟩
  filter_upwards [hl, hu, eventually_ge_atTop 2] with k h₁ h₂ hk
  have hk₀ : 0 < k := by omega
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk₀
  have hd := (le_cStar_iff (d := 2) hk₀ (Nat.one_le_pow 2 k hk₀)).mpr
    (minimumSide_pow_sub_one (by decide : 2 ≤ 2) hk)
  have hd' : 0 < (cStar 2 k : ℝ) := by exact_mod_cast (show 0 < cStar 2 k by omega)
  change ‖(SquarePacking.cStar k : ℝ)‖ ≤ C * ‖(k : ℝ) ^ q‖ at h₂
  rw [← cStar_two hk₀, Real.norm_eq_abs, abs_of_pos hd', Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hk' _)] at h₂
  apply (le_div_iff₀ hd').mpr
  calc
    _ ≤ c / C * (k : ℝ) ^ (p - q) * (C * (k : ℝ) ^ q) := by gcongr
    _ = c * ((k : ℝ) ^ (p - q) * (k : ℝ) ^ q) := by field_simp
    _ = c * (k : ℝ) ^ p := by rw [← Real.rpow_add hk', sub_add_cancel]
    _ ≤ _ := h₁

/-- Any positive exponent gap forces the ratio to tend to infinity. -/
theorem tendsto_cStar_ratio_of_bounds {p q : ℝ} (hpq : q < p)
    (lower : ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ p ≤ (cStar 3 k : ℝ))
    (upper : (fun k : ℕ => (SquarePacking.cStar k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ q)) :
    Tendsto (fun k : ℕ => (cStar 3 k : ℝ) / (cStar 2 k : ℝ)) atTop atTop := by
  obtain ⟨b, hb, h⟩ := cStar_ratio_of_bounds lower upper
  exact tendsto_atTop_mono' atTop h ((tendsto_const_mul_atTop_of_pos hb).mpr
    ((tendsto_rpow_atTop (sub_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop))

/-- The two quantitative ratio exponents in the manuscript. Each implication names
the planar construction it needs through its upper exponent. -/
theorem cStar_ratio_exponents_of_counting {A : ℝ} (hA : 0 < A) (count : CubicCountingEstimate A) :
    ((fun k : ℕ => (SquarePacking.cStar k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ)) →
      ∃ b > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
        b * (k : ℝ) ^ (41 / 60 : ℝ) ≤ (cStar 3 k : ℝ) / (cStar 2 k : ℝ)) ∧
    ((fun k : ℕ => (SquarePacking.cStar k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (3 / 8 : ℝ)) →
      ∃ b > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
        b * (k : ℝ) ^ (17 / 24 : ℝ) ≤ (cStar 3 k : ℝ) / (cStar 2 k : ℝ)) := by
  have lower := cStar_three_thirteen_twelfths_of_counting hA count
  constructor
  · intro upper
    simpa only [show (13 / 12 : ℝ) - 2 / 5 = 41 / 60 by norm_num] using
      cStar_ratio_of_bounds lower upper
  · intro upper
    simpa only [show (13 / 12 : ℝ) - 3 / 8 = 17 / 24 by norm_num] using
      cStar_ratio_of_bounds lower upper

end SquarePacking.HypercubePacking
