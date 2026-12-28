module

public import SquarePacking.WastedSpace.ThreeAngles.Board
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rounding and optimizing the wall slope -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (eta)

open FourAngles (Scale)

def scaleFactor (Δ : ℝ) := 16 * Real.sqrt (4/3) * Δ

theorem root_bounds : 1 ≤ Real.sqrt (4/3) ∧ Real.sqrt (4/3) ≤ 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4/3)
  have p := Real.sqrt_nonneg (4/3 : ℝ)
  constructor <;> nlinarith

theorem factor_pos {Δ : ℝ} (dp : 0 < Δ) : 0 < scaleFactor Δ := by
  unfold scaleFactor
  positivity

variable {F : Layout} {x Δ : ℝ}

/-- Using t ≥ q is sufficient for the errors. The leading term needs the
sharper inequality p² ≤ 2q = 4t/3. -/
theorem band_cost (h : Scale F.neg) (xm : 1 ≤ x)
    (size : (F.neg.m : ℝ) ∈ Icc (x ^ 8) (x ^ 8 + 2)) (dp : 0 < Δ) (du : Δ ≤ 1) :
    rate F * (2*Δ*(F.neg.m : ℝ)^2 + 5*F.neg.m) ≤
      16/3*Real.sqrt (4/3)*Δ*x^12 + 30500*x^11 := by
  have xp : 0 < x := zero_lt_one.trans_le xm
  have t := (FourAngles.scales h xm size.1).1
  have b : F.pos.p * x^4 ≤ Real.sqrt (4/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4/3)]
    rw [F.ratio] at t
    linarith only [t,mul_le_mul_of_nonneg_right (FourAngles.Layer.p_sq F.pos)
      (show 0 ≤ x^8 by positivity)]
  have c : eta F.pos * x ≤ 2 :=
    (FourAngles.scales F.scale xm (show x^8 ≤ (F.pos.m : ℝ) by
      linarith only [size.1,width_eq h, F.neg.mlarge])).2.2
  have x8 : 1 ≤ x^8 := one_le_pow₀ xm
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) F.neg.m) size.2 2
  have hgt : 2*Δ*(F.neg.m : ℝ)^2 + 5*F.neg.m ≤ 2*Δ*x^16 + 31*x^8 := by
    linarith only [mul_le_mul_of_nonneg_left sq dp.le,du,x8,size.2,
      mul_le_mul_of_nonneg_right du (show 0 ≤ x^8 by positivity)]
  have ru : rate F ≤ 1 := by
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right F.scale.tiny F.pos.pnn,F.pos.psmall]
  have aux := mul_le_mul c (b.trans root_bounds.2)
    (mul_nonneg F.pos.pnn (by positivity)) (by norm_num)
  have main := mul_le_mul_of_nonneg_right b (show 0 ≤ Δ*x^12 by positivity)
  have err := mul_le_mul_of_nonneg_right aux (show 0 ≤ Δ*x^11 by positivity)
  have loss := mul_le_mul_of_nonneg_left hgt (rate_pos F).le
  have extra := mul_le_mul_of_nonneg_right ru (show 0 ≤ x^8 by positivity)
  unfold rate at loss extra ⊢
  linarith only [main,err,loss,extra, mul_le_mul_of_nonneg_right du
    (show 0 ≤ x^11 by positivity),pow_le_pow_right₀ xm (show 8 ≤ 11 by decide),
    show 0 ≤ x^11 by positivity]

theorem scaled_bound (k : ℕ) {x Δ L : ℝ} (dp : 0 < Δ) (du : Δ ≤ 1)
    (split : L = (k : ℝ) + 1 - Δ) (side : L = scaleFactor Δ * x ^ 20)
    (big : 512 ≤ x) (space : 8 ≤ Δ * x ^ 4) :
    orientationWaste 3 L ≤ 10 / 3 * scaleFactor Δ * x ^ 12 + 125000 * x ^ 11 := by
  obtain ⟨F,h,size⟩ := choose_layout big
  have xm : 1 ≤ x := by linarith
  have xp := zero_lt_one.trans_le xm
  have sf := factor_pos dp
  have sfh : scaleFactor Δ ≤ 32 := by
    unfold scaleFactor
    linarith only [du,mul_le_mul_of_nonneg_right root_bounds.2 dp.le]
  have y : (F.neg.m : ℝ) ≤ 3*x^8 := by linarith only [size.2,one_le_pow₀ (n := 8) xm]
  have g : 72 ≤ scaleFactor Δ * x^4 := by
    unfold scaleFactor
    linarith only [space,mul_le_mul_of_nonneg_right root_bounds.1
      (show 0 ≤ Δ*x^4 by positivity)]
  have hg : 8*(F.neg.m : ℝ)^2 ≤ L := by
    linarith only [side,pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) F.neg.m) y 2,
      mul_le_mul_of_nonneg_right g (show 0 ≤ x^16 by positivity)]
  have t := (FourAngles.scales h xm size.1).1
  have t2 := pow_le_pow_left₀ (show 0 ≤ F.neg.t*x^8 from mul_nonneg F.neg.ht.le (by positivity)) t 2
  have u : L*F.neg.t ≤ scaleFactor Δ*x^12 := by
    rw [side]
    linarith only [mul_le_mul_of_nonneg_right t (show 0 ≤ scaleFactor Δ*x^12 by positivity)]
  have v : L*F.neg.t^2 ≤ 32*x^4 := by
    rw [side]
    linarith only [mul_le_mul_of_nonneg_right t2 (show 0 ≤ scaleFactor Δ*x^4 by positivity),
      mul_le_mul_of_nonneg_right sfh (show 0 ≤ x^4 by positivity)]
  have e : scaleFactor Δ = 16*Real.sqrt (4/3)*Δ := rfl
  linarith only [board h k dp du split hg, u,v,band_cost h xm size dp du,y,width_eq h,
    congrArg (fun z => z*x^12) e,pow_le_pow_right₀ xm (show 8 ≤ 11 by decide),
    pow_le_pow_right₀ xm (show 4 ≤ 11 by decide),show 0 ≤ x^11 by positivity]

end SquarePacking.WastedSpace.ThreeAngles
