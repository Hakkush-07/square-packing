module

public import SquarePacking.Finite.Interpolation.Price
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tapering the middle of the board

Each coordinate has its own inverse. The projection argument needs the
mean ramp height over the first half of a doubled offset, in either
direction from the center.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Finite.Interpolation.Board

variable (b : Board)

def start := (b.L - b.w) / 2 + 0.708
def finish := b.L - b.start
def height (x : ℝ) := max 0 (min 1 (min ((x - b.start) / b.r) ((b.finish - x) / b.r)))
def contract (t x : ℝ) := x - t * ∫ u in (0 : ℝ)..x, b.height u

theorem height_mem (x : ℝ) : b.height x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem continuous_height : Continuous b.height := by
  unfold height
  fun_prop

theorem variation_le (x y : ℝ) : |b.height x - b.height y| ≤ |x - y| / b.r := by
  have hr := b.ramp
  unfold height
  refine (abs_max_sub_max_le_max ..).trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
  refine (abs_min_sub_min_le_max ..).trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · rw [← sub_div, abs_div, abs_of_pos hr, sub_sub_sub_cancel_right]
  · rw [← sub_div, abs_div, abs_of_pos hr, sub_sub_sub_cancel_left, abs_sub_comm]

/-- The error in a doubled horizontal or vertical displacement. The sign σ
allows either direction and the estimate includes endpoints of the ramps. -/
theorem displacement (x σ d : ℝ) (hs : |σ| = 1) (hd : 0 ≤ d) :
    |2 * (∫ v in (0 : ℝ)..d / 2, b.height (x + σ * v)) - d * b.height x| ≤
      d ^ 2 / (4 * b.r) := by
  have hr := b.ramp
  have hc : Continuous (fun v => b.height (x + σ * v)) := by
    exact b.continuous_height.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hf := hc.intervalIntegrable (0 : ℝ) (d / 2) (μ := volume)
  have hi : IntervalIntegrable (fun _ => b.height x) volume 0 (d / 2) := intervalIntegrable_const
  have hl : IntervalIntegrable (fun v => v * b.r⁻¹) volume 0 (d / 2) :=
    (continuous_id.mul continuous_const).intervalIntegrable ..
  have hp (v : ℝ) (hv : v ∈ Icc 0 (d / 2)) :
      |b.height (x + σ * v) - b.height x| ≤ v * b.r⁻¹ := by
    simpa only [add_sub_cancel_left, abs_mul, hs, one_mul, abs_of_nonneg hv.1,
      div_eq_mul_inv] using b.variation_le (x + σ * v) x
  have h₁ := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ d / 2)
    (hf.sub hi) hl (fun v hv => (le_abs_self _).trans (hp v hv))
  have h₂ := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ d / 2)
    (hi.sub hf) hl (fun v hv => by
      apply (le_abs_self _).trans
      rw [abs_sub_comm]
      exact hp v hv)
  rw [intervalIntegral.integral_sub hf hi] at h₁
  rw [intervalIntegral.integral_sub hi hf] at h₂
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const,
    integral_id] at h₁ h₂
  rw [show d ^ 2 / (4 * b.r) = d ^ 2 * b.r⁻¹ / 4 by ring]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem contract_mono {t : ℝ} (ht : 0 ≤ t) (h : t < 1) : StrictMono (b.contract t) := by
  intro x y hxy
  have h₁ := intervalIntegral.integral_mono_on hxy.le
    (b.continuous_height.intervalIntegrable x y (μ := volume)) intervalIntegrable_const
    (fun v _ => (b.height_mem v).2)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h₁
  have add := intervalIntegral.integral_add_adjacent_intervals
    (b.continuous_height.intervalIntegrable 0 x (μ := volume))
    (b.continuous_height.intervalIntegrable x y)
  unfold contract
  rw [← add]
  linarith [mul_le_mul_of_nonneg_left h₁ ht, mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)]

theorem inverse {t y : ℝ} (ht : 0 ≤ t) (h : t < 1) (hy : y ∈ Icc 0 (b.contract t b.L)) :
    ∃! x, x ∈ Icc 0 b.L ∧ b.contract t x = y := by
  have hc : Continuous (b.contract t) := continuous_id.sub (continuous_const.mul
    (intervalIntegral.continuous_primitive
      (fun _ _ => b.continuous_height.intervalIntegrable ..) 0))
  have h₀ : b.contract t 0 = 0 := by simp [contract]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (b.W_pos.trans b.W_lt).le hc.continuousOn
    (show y ∈ Icc (b.contract t 0) (b.contract t b.L) by rwa [h₀])
  exact ⟨x, ⟨hx, he⟩, fun _ hz => (b.contract_mono ht h).injective (hz.2.trans he.symm)⟩

theorem reflect (x : ℝ) : b.height (b.L - x) = b.height x := by
  unfold height finish
  rw [show b.L - x - b.start = b.L - b.start - x by ring,
    show b.L - b.start - (b.L - x) = x - b.start by ring, min_comm
      ((b.L - b.start - x) / b.r)]

private theorem moment (n : ℕ) (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..b.L, b.height x ^ n) =
      2 * ((b.r ^ (n + 1) / (n + 1 : ℝ)) / b.r ^ n + (b.L / 2 - (b.start + b.r))) := by
  have hr := b.ramp
  have h₀ : 0 ≤ b.start := by unfold start; linarith [b.core]
  have h₁ : b.start ≤ b.start + b.r := by linarith
  have h₂ : b.start + b.r ≤ b.L / 2 := by unfold start; linarith [b.span, b.width]
  let f (x : ℝ) := b.height x ^ n
  have hi (x y : ℝ) : IntervalIntegrable f volume x y :=
    (b.continuous_height.pow n).intervalIntegrable ..
  have hzero : (∫ x in (0 : ℝ)..b.start, f x) = ∫ _ : ℝ in (0 : ℝ)..b.start, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le h₀
    intro x hx
    have h : b.height x = 0 :=
      max_eq_left ((min_le_right ..).trans ((min_le_left ..).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le) hr.le)))
    exact (congrArg (fun u : ℝ => u ^ n) h).trans (zero_pow hn)
  have hrise : (∫ x in b.start..b.start + b.r, f x) =
      ∫ x in b.start..b.start + b.r, (x - b.start) ^ n / b.r ^ n := by
    apply intervalIntegral.integral_congr_Ioo_of_le h₁
    intro x hx
    have h : b.height x = (x - b.start) / b.r := by
      unfold height finish
      rw [min_eq_left (div_le_div_of_nonneg_right (by linarith [hx.2]) hr.le),
        min_eq_right ((div_le_one hr).mpr (by linarith [hx.2])),
        max_eq_right (div_nonneg (sub_nonneg.mpr hx.1.le) hr.le)]
    exact (congrArg (fun u : ℝ => u ^ n) h).trans (div_pow ..)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ n), sub_self,
    add_sub_cancel_left, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero] at hrise
  have hflat : (∫ x in b.start + b.r..b.L / 2, f x) =
      ∫ _ : ℝ in b.start + b.r..b.L / 2, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le h₂
    intro x hx
    have h : b.height x = 1 := by
      unfold height finish
      rw [min_eq_left (le_min ((one_le_div hr).mpr (by linarith [hx.1]))
        ((one_le_div hr).mpr (by linarith [hx.2]))), max_eq_right zero_le_one]
    exact (congrArg (fun u : ℝ => u ^ n) h).trans (one_pow n)
  have hrfl : (∫ x in b.L / 2..b.L, f x) = ∫ x in (0 : ℝ)..b.L / 2, f x := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := b.L / 2) f b.L
    simpa only [f, reflect, show b.L - b.L / 2 = b.L / 2 by ring, sub_zero] using h.symm
  change (∫ x in (0 : ℝ)..b.L, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (b.L / 2)) (hi _ b.L),
    hrfl, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (b.start + b.r)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 b.start) (hi _ _),
    hzero, hflat, hrise, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]
  ring

theorem height_integral : (∫ x in (0 : ℝ)..b.L, b.height x) = b.W := by
  have h := b.moment 1 (by decide)
  simp only [pow_one] at h
  rw [h]
  have hr := b.ramp
  norm_num [start]
  field_simp
  linarith only [b.span]

theorem shortened (t : ℝ) : b.contract t b.L = b.L - t * b.W := by
  rw [contract, height_integral]

theorem height_squared : (∫ x in (0 : ℝ)..b.L, b.height x ^ 2) = b.W - b.r / 3 := by
  rw [b.moment 2 (by decide)]
  have hr := b.ramp
  norm_num [start]
  field_simp
  linarith only [b.span]

/-- The shorter board uses the Jacobian factor 1 - t h in the ramp integral. -/
theorem weighted_height (t : ℝ) :
    (∫ x in (0 : ℝ)..b.L, b.height x * (1 - t * b.height x)) =
      b.W - t * (b.W - b.r / 3) := by
  have eq (x : ℝ) : b.height x * (1 - t * b.height x) = b.height x - t * b.height x ^ 2 := by
    ring
  have hc : Continuous (fun x => t * b.height x ^ 2) :=
    continuous_const.mul (b.continuous_height.pow 2)
  simp only [eq]
  rw [intervalIntegral.integral_sub (b.continuous_height.intervalIntegrable ..)
      (hc.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, height_integral, height_squared]

end SquarePacking.Finite.Interpolation.Board
