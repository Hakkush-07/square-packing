module

public import SquarePacking.WastedSpace.FourAngles.BandHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Explicit error at the optimized reciprocal slope -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

def scaleFactor (Δ : ℝ) := 12 * Real.sqrt 2 * Δ

variable {x Δ L : ℝ} {f : Frame}

theorem scale_frame (big : 512 ≤ x) :
    ∃ f : Frame, Scale f ∧ (f.m : ℝ) ∈ Icc (x ^ 8) (x ^ 8 + 1) := by
  have p : 0 ≤ x := by linarith
  let m := ⌈x ^ 8⌉₊
  have lo : x ^ 8 ≤ (m : ℝ) := Nat.le_ceil _
  have hi : (m : ℝ) ≤ x ^ 8+1 := (Nat.ceil_lt_add_one (pow_nonneg p 8)).le
  have b : (512 : ℝ)^8 ≤ m := (pow_le_pow_left₀ (by norm_num) big 8).trans lo
  obtain ⟨g,e,_,tm,_⟩ := reciprocal_frame m
    (by exact_mod_cast (show (100000000 : ℝ) ≤ m by linarith only [b]))
  rw [← e] at b lo hi
  refine ⟨g,⟨tm,eta_of_slope (by norm_num) ?_⟩,lo,hi⟩
  linarith only [tm,mul_le_mul_of_nonneg_left b g.ht.le]

theorem scales (h : Scale f) (xp : 1 ≤ x) (lo : x ^ 8 ≤ (f.m : ℝ)) :
    f.t * x ^ 8 ≤ 1 ∧ f.p * x^4 ≤ Real.sqrt 2 ∧ eta f * x ≤ 2 := by
  have a := (mul_le_mul_of_nonneg_left lo f.ht.le).trans_eq h.tm
  have b : f.p * x^4 ≤ Real.sqrt 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [a,mul_le_mul_of_nonneg_right (Layer.p_sq f) (show 0 ≤ x ^ 8 by positivity)]
  refine ⟨a,b,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by norm_num)
  rw [mul_pow,eta_fourth]
  nlinarith only [b,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Keep the factor Δ in the reset error. The remaining term pays for
rounding the width and the height, including very short bands. -/
theorem band_cost_split (h : Scale f) (xm : 1 ≤ x)
    (size : (f.m : ℝ) ∈ Icc (x ^ 8) (x ^ 8 + 1)) (dp : 0 < Δ) (du : Δ ≤ 1) :
    rate f * (2*Δ*(f.m : ℝ)^2 + 5*f.m) ≤ 4*Real.sqrt 2*Δ*x^12 + 7250*Δ*x^11 + 16*x^8 := by
  have xp : 0 < x := zero_lt_one.trans_le xm
  obtain ⟨_,b,c⟩ := scales h xm size.1
  have x8 : 1 ≤ x ^ 8 := one_le_pow₀ xm
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) f.m) size.2 2
  have hgt : 2*Δ*(f.m : ℝ)^2 + 5*f.m ≤ 2*Δ*x^16 + 16*x ^ 8 := by
    linarith only [mul_le_mul_of_nonneg_left sq dp.le, du, x8, size.2,
      mul_le_mul_of_nonneg_right du (show 0 ≤ x ^ 8 by positivity)]
  have rp := rate_pos f
  have ru : rate f ≤ 1 := by
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right h.tiny f.pnn,f.psmall]
  have root : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have aux := mul_le_mul c (b.trans root) (mul_nonneg f.pnn (by positivity)) (by norm_num)
  have main := mul_le_mul_of_nonneg_right b (show 0 ≤ Δ*x^12 by positivity)
  have err := mul_le_mul_of_nonneg_right aux (show 0 ≤ Δ*x^11 by positivity)
  have loss := mul_le_mul_of_nonneg_left hgt rp.le
  have extra := mul_le_mul_of_nonneg_right ru (show 0 ≤ x ^ 8 by positivity)
  unfold rate at loss extra ⊢
  linarith only [main,err,loss,extra,show 0 ≤ Δ*x^11 by positivity]

theorem band_cost (h : Scale f) (xm : 1 ≤ x)
    (size : (f.m : ℝ) ∈ Icc (x ^ 8) (x ^ 8 + 1)) (dp : 0 < Δ) (du : Δ ≤ 1) :
    rate f * (2*Δ*(f.m : ℝ)^2 + 5*f.m) ≤ 4*Real.sqrt 2*Δ*x^12 + 7300*x^11 := by
  have xp : 0 < x := zero_lt_one.trans_le xm
  linarith only [band_cost_split h xm size dp du, mul_le_mul_of_nonneg_right du
    (show 0 ≤ x^11 by positivity),
    pow_le_pow_right₀ xm (show 8 ≤ 11 by decide),show 0 ≤ x^11 by positivity]

end SquarePacking.WastedSpace.FourAngles
