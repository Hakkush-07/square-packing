module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scale and width of a single band

Use the two ceilings of Hosono's §10. Dividing the first ceiling by
k^(1/80) bounds the error before taking the tenth power. The width
estimate and its range are independent of the packing construction.
-/

@[expose] public section
noncomputable section

open Filter Topology Asymptotics

namespace SquarePacking.Deficiency.Rectangle

/-- The coefficient for a single band with two ends. -/
def kappa : ℝ := 32 / (18 : ℝ) ^ (3 / 8 : ℝ)

theorem kappa_pos : 0 < kappa := by unfold kappa; positivity

namespace Band

def rho : ℝ := (18 : ℝ) ^ (-(1 / 8) : ℝ)

/-- The integer tenth power used as the construction scale. -/
def scale (k : ℕ) : ℝ :=
  (⌈(rho * (k : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 10 : ℝ)⌉₊ : ℝ) ^ 10

def ratio (k : ℕ) : ℝ := scale k / (k : ℝ) ^ (1 / 8 : ℝ)

/-- Nominal width before shortening, denoted by b in Hosono's frame. -/
def width (k : ℕ) : ℕ := ⌈scale k * Real.sqrt ((k : ℝ) / 2)⌉₊

theorem rho_pos : 0 < rho := by unfold rho; positivity

theorem scale_eq {k : ℕ} (hk : 0 < k) : scale k = ratio k * (k : ℝ) ^ (1 / 8 : ℝ) :=
  (div_mul_cancel₀ _ (by positivity : (k : ℝ) ^ (1 / 8 : ℝ) ≠ 0)).symm

theorem one_le_scale {k : ℕ} (hk : 0 < k) : 1 ≤ scale k := by
  have hr := rho_pos
  apply one_le_pow₀
  exact_mod_cast Nat.one_le_ceil_iff.mpr
    (by positivity : 0 < (rho * (k : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 10 : ℝ))

private theorem round_tenth {t z : ℝ} (ht : 0 < t) (hz : 1 ≤ z) :
    t ^ 10 ≤ ((⌈t * z⌉₊ : ℝ) / z) ^ 10 ∧
    ((⌈t * z⌉₊ : ℝ) / z) ^ 10 - t ^ 10 ≤ 10 * (t + 1) ^ 9 / z := by
  have pz := zero_lt_one.trans_le hz
  let y := (⌈t * z⌉₊ : ℝ) / z
  have low : t ≤ y := (le_div_iff₀ pz).mpr (Nat.le_ceil _)
  have gap : y - t ≤ 1 / z := by
    rw [sub_le_iff_le_add']
    unfold y
    rw [div_le_iff₀ pz, add_mul, div_mul_cancel₀ _ pz.ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have bound : y ≤ t + 1 := by linarith [one_div_le_one_div_of_le one_pos hz]
  refine ⟨pow_le_pow_left₀ ht.le low _, ?_⟩
  have diff := abs_pow_sub_pow_le y t 10
  rw [abs_of_nonneg (sub_nonneg.mpr low), abs_of_pos (ht.trans_le low),
    abs_of_pos ht, max_eq_left low] at diff
  calc
    _ ≤ (y - t) * (10 : ℝ) * y ^ 9 := by
      simpa only [Nat.cast_ofNat] using (le_abs_self _).trans diff
    _ ≤ (1 / z) * 10 * (t + 1) ^ 9 := by
      have py := ht.trans_le low
      gcongr
    _ = _ := by ring

/-- Rounding the scale up costs at most a constant times k^(-1/80). -/
theorem ratio_error :
    ∃ A > (0 : ℝ), ∀ {k : ℕ}, 0 < k → rho ≤ ratio k ∧
      ratio k - rho ≤ A / (k : ℝ) ^ (1 / 80 : ℝ) := by
  let t := rho ^ (1 / 10 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos rho_pos _
  refine ⟨10 * (t + 1) ^ 9, by positivity, ?_⟩
  intro k hk
  have pk : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let z := (k : ℝ) ^ (1 / 80 : ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow pk (by norm_num)
  have et : t ^ 10 = rho := by
    unfold t
    rw [← Real.rpow_mul_natCast rho_pos.le]
    norm_num
  have ez : z ^ 10 = (k : ℝ) ^ (1 / 8 : ℝ) := by
    unfold z
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have base : (rho * (k : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 10 : ℝ) = t * z := by
    rw [Real.mul_rpow rho_pos.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num [t, z]
  have h := round_tenth ht hz
  rw [et, div_pow, ez, ← base] at h
  exact h

theorem power_growth {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ p) atTop atTop :=
  (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop

theorem ratio_limit : Tendsto ratio atTop (𝓝 rho) := by
  obtain ⟨A, _, bound⟩ := ratio_error
  have err : Tendsto (fun k : ℕ => A / (k : ℝ) ^ (1 / 80 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (power_growth (by norm_num))
  have upper := err.const_add rho
  rw [add_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk using (bound hk).1
  · filter_upwards [eventually_gt_atTop 0] with k hk using sub_le_iff_le_add'.mp (bound hk).2

theorem unrounded_width {k : ℕ} (hk : 0 < k) :
    scale k * Real.sqrt ((k : ℝ) / 2) = ratio k / Real.sqrt 2 * (k : ℝ) ^ (5 / 8 : ℝ) := by
  rw [scale_eq hk, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_eq_rpow (k : ℝ),
    show (5 / 8 : ℝ) = 1 / 8 + 1 / 2 by norm_num, Real.rpow_add (Nat.cast_pos.mpr hk)]
  ring

theorem width_limit :
    Tendsto (fun k : ℕ => (width k : ℝ) / (k : ℝ) ^ (5 / 8 : ℝ)) atTop
      (𝓝 (rho / Real.sqrt 2)) := by
  have err : Tendsto (fun k : ℕ => 1 / (k : ℝ) ^ (5 / 8 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (power_growth (by norm_num))
  have lo := ratio_limit.div_const (Real.sqrt 2)
  have hi := lo.add err
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    rw [le_div_iff₀ (by positivity), ← unrounded_width hk]
    exact Nat.le_ceil _
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have pos : 0 < (k : ℝ) ^ (5 / 8 : ℝ) := by positivity
    rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne', ← unrounded_width hk]
    exact (Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans (one_le_scale hk))
      (Real.sqrt_nonneg _))).le

theorem width_asymptotic :
    (fun k : ℕ => (width k : ℝ)) ~[atTop]
      (fun k => rho / Real.sqrt 2 * (k : ℝ) ^ (5 / 8 : ℝ)) := by
  have h := width_limit.div_const (rho / Real.sqrt 2)
  rw [div_self (div_pos rho_pos (by positivity)).ne'] at h
  apply isEquivalent_of_tendsto_one
  simpa only [Pi.div_def, div_div, mul_comm (rho / Real.sqrt 2)] using h

/-- In particular the right band exists in the range of the original frame. -/
theorem width_range : ∀ᶠ k : ℕ in atTop, 2 < width k ∧ width k < k := by
  let c := rho / Real.sqrt 2
  have pc : 0 < c := div_pos rho_pos (by positivity)
  have grow : Tendsto (fun k : ℕ => c / 2 * (k : ℝ) ^ (5 / 8 : ℝ)) atTop atTop :=
    (power_growth (by norm_num)).const_mul_atTop (half_pos pc)
  filter_upwards [eventually_gt_atTop 0, grow.eventually (eventually_gt_atTop 2),
    width_limit.eventually (lt_mem_nhds (half_lt_self pc)),
    width_limit.eventually (gt_mem_nhds (lt_add_one c)),
    (power_growth (by norm_num : (0 : ℝ) < 3 / 8)).eventually (eventually_gt_atTop (c + 1))]
      with k hk big lo hi large
  have pos : 0 < (k : ℝ) ^ (5 / 8 : ℝ) := by positivity
  constructor
  · exact_mod_cast big.trans ((lt_div_iff₀ pos).mp lo)
  · have h := (div_lt_iff₀ pos).mp (hi.trans large)
    rw [← Real.rpow_add (Nat.cast_pos.mpr hk), show (3 / 8 : ℝ) + 5 / 8 = 1 by norm_num,
      Real.rpow_one] at h
    exact_mod_cast h

end Band

end SquarePacking.Deficiency.Rectangle
