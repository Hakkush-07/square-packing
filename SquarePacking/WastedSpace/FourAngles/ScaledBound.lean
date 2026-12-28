module

public import SquarePacking.WastedSpace.FourAngles.Optimized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A uniform bound in the scaled variable -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

theorem factor_pos {Δ : ℝ} (dp : 0 < Δ) : 0 < scaleFactor Δ := by
  unfold scaleFactor
  positivity

theorem factor_bounds_root : 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have p := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

/-- At x = (L/(12√2Δ))^(1/20) the two leading terms are both of degree
twelve. All rounding and reset losses are bounded by 30000 x^11. -/
theorem scaled_bound (k : ℕ) {x Δ L : ℝ} (dp : 0 < Δ) (du : Δ ≤ 1)
    (split : L = (k : ℝ) + 1 - Δ) (side : L = scaleFactor Δ * x ^ 20)
    (big : 512 ≤ x) (space : 4 ≤ Δ * x ^ 4) :
    orientationWaste 4 L ≤ 10 / 3 * scaleFactor Δ * x ^ 12 + 30000 * x ^ 11 := by
  obtain ⟨f,h,size⟩ := scale_frame big
  have xm : 1 ≤ x := by linarith
  have xp := zero_lt_one.trans_le xm
  have sf := factor_pos dp
  have sfh : scaleFactor Δ ≤ 24 := by
    unfold scaleFactor
    linarith only [du,mul_le_mul_of_nonneg_right factor_bounds_root.2 dp.le]
  have y : (f.m : ℝ) ≤ 2*x^8 := by linarith only [size.2,one_le_pow₀ (n := 8) xm]
  have g : 32 ≤ scaleFactor Δ * x^4 := by
    unfold scaleFactor
    linarith only [space,mul_le_mul_of_nonneg_right factor_bounds_root.1
      (show 0 ≤ Δ*x^4 by positivity)]
  have hg : 8*(f.m : ℝ)^2 ≤ L := by
    linarith only [side,pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) f.m) y 2,
      mul_le_mul_of_nonneg_right g (show 0 ≤ x^16 by positivity)]
  have t := (scales h xm size.1).1
  have t2 := pow_le_pow_left₀ (show 0 ≤ f.t*x^8 from mul_nonneg f.ht.le (by positivity)) t 2
  have u : L*f.t ≤ scaleFactor Δ*x^12 := by
    rw [side]
    linarith only [mul_le_mul_of_nonneg_right t (show 0 ≤ scaleFactor Δ*x^12 by positivity)]
  have v : L*f.t^2 ≤ 24*x^4 := by
    rw [side]
    linarith only [mul_le_mul_of_nonneg_right t2 (show 0 ≤ scaleFactor Δ*x^4 by positivity),
      mul_le_mul_of_nonneg_right sfh (show 0 ≤ x^4 by positivity)]
  have e : scaleFactor Δ = 12*Real.sqrt 2*Δ := rfl
  linarith only [board h k dp du split hg, u,v,band_cost h xm size dp du,y,
    congrArg (fun z => z*x^12) e,pow_le_pow_right₀ xm (show 8 ≤ 11 by decide),
    pow_le_pow_right₀ xm (show 4 ≤ 11 by decide),show 0 ≤ x^11 by positivity]

end SquarePacking.WastedSpace.FourAngles
