module

public import SquarePacking.WastedSpace.CompressionAngles.Explicit.Scale
public import SquarePacking.WastedSpace.CompressionAngles.Explicit.Sides
public import SquarePacking.WastedSpace.CompressionAngles.Explicit.Tilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cancellation in the four end budgets -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles.Explicit

open Staircase Set

private theorem leading {M b t z : ℝ} (T : Tilt M t z) (big : 12 ≤ t)
    (bp : 0 ≤ b) (bu : b ≤ 2 / 3 * t ^ 3 + 1) (bz : 2 ≤ b * z) :
    (T.p + T.h) * M ^ 2 / 2 - b ≤ 3.14 * t ^ 2 + 6.63 * t := by
  have tp : 0 < t := by linarith
  let x := 1 / t
  have xp : 0 < x := by unfold x; positivity
  have xt : x * t = 1 := one_div_mul_cancel tp.ne'
  have xl : x ≤ 1 / 12 := by nlinarith
  have v : M * T.q - 2 = 4.71 * x + 3.6 * x ^ 2 := by
    unfold x
    linarith only [T.loss]
  have v' : M * T.q - 2 ≤ 5.01 * x := by
    linarith only [v, mul_le_mul_of_nonneg_left xl xp.le]
  have sq : (M * T.q) ^ 2 ≤ 4 + 4 * (4.71 * x + 9.88 * x ^ 2) := by
    linarith only [v, sq_nonneg x, pow_le_pow_left₀
      (show 0 ≤ M * T.q - 2 by rw [v]; positivity) v' 2]
  have k := add_pos T.pp T.hp
  have up : (T.p + T.h) * M ^ 2 / 2 - b ≤ b * (4.71 * x + 9.88 * x ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_left sq bp,
      mul_le_mul_of_nonneg_left bz (mul_nonneg k.le (sq_nonneg M)),
      congrArg (fun v => b * M ^ 2 * v) T.slope]
  apply up.trans
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos tp)
  have e : (4.71 * x + 9.88 * x ^ 2) * t ^ 2 = 4.71 * t + 9.88 := by
    linarith only [congrArg (fun v => v * t) xt, congrArg (fun v => v ^ 2) xt]
  rw [mul_assoc, e]
  linarith only [mul_le_mul_of_nonneg_right bu (show 0 ≤ 4.71 * t + 9.88 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) big 2) tp.le,
    pow_le_pow_left₀ (by norm_num) big 3]

theorem end_fit {b M : ℕ} {S : Strip} {t : ℝ} (T : Tilt M t S.z)
    {A : Set ℝ} (zero : 0 ∈ A) (ang : Real.arctan T.p ∈ A)
    (big : 12 ≤ t) (bl : 2 / 3 * t ^ 3 ≤ b) (bu : (b : ℝ) ≤ 2 / 3 * t ^ 3 + 1)
    (ml : 2 / 3 * t ^ 2 ≤ M) (mu : (M : ℝ) ≤ 2 / 3 * t ^ 2 + 1)
    (rise : S.r = M - (2 + 2.26 * (1 / t))) (short : S.w < b)
    (loss : M * ((b : ℝ) - S.w) ≤ 0.01) (bz : 2 ≤ b * S.z) (high : S.r + S.z * S.w ≤ M) :
    Fits A (roof S.w S.r S.z) ((M - (1 : ℝ)) * b - (3.81 * t ^ 2 + 13.5 * t)) := by
  have tp : 0 < t := by linarith
  have t2 := pow_le_pow_left₀ (by norm_num) big 2
  have m : 3 ≤ (M : ℝ) := by linarith
  have mu' : (M : ℝ) ≤ 0.674 * t ^ 2 := by linarith
  have k := add_pos T.pp T.hp
  have wide : 0 ≤ S.w - (T.p + T.h) * (M + 1) - (T.d - 1 : ℝ) := by
    have sw : (b : ℝ) - S.w ≤ 0.01 := by
      linarith only [loss, short, mul_le_mul_of_nonneg_right m (sub_nonneg.mpr short.le)]
    have kl : T.p + T.h ≤ 1 := by nlinarith [T.ku]
    have dl : T.d - 1 ≤ 1 := by nlinarith [T.du]
    linarith only [dl, sw, bl, mu, t2, mul_le_mul_of_nonneg_right big (sq_nonneg t),
      mul_le_mul_of_nonneg_right kl (show 0 ≤ (M : ℝ) + 1 by positivity)]
  let width := S.w - (T.p + T.h) * (M + 1) - (T.d - 1 : ℝ)
  let P := ⌊width⌋₊
  have ap := sub_pos.mpr T.ql
  obtain ⟨co, si⟩ := angle ap T.unit
  let B : Block := ⟨M,P,S.w,S.r,S.z,T.p,T.h, width - P,T.q,T.d,1 - T.q,Real.arctan T.p,
    S.zp,T.pp,T.hp, sub_nonneg.mpr (Nat.floor_le wide), by
      linarith only [show width < (P : ℝ) + 1 from Nat.lt_floor_add_one width],
    T.qp, ap, co, si, by ring,T.spacing,T.gap,T.slope, by unfold width; ring,
    rise.symm ▸ T.low, high⟩
  have pl : 2 * T.p < 1 := by nlinarith [T.pu,T.pp]
  have hl : 2 * T.h < 1 := by nlinarith [T.ku,T.pp,T.hp]
  have tall : M - (3 : ℝ) ≤ S.r := by linarith [show 1 / t ≤ 1 / 12 by gcongr]
  have fit := B.complete zero ang (show 3 ≤ M by exact_mod_cast m) tall pl hl
  apply fit.lower
  have ip : 1 / (8 * T.p) ≤ 0.053 * t := by
    rw [div_le_iff₀ (mul_pos (by norm_num) T.pp)]
    linarith only [T.pl]
  have ih : 1 / (8 * T.h) ≤ 0.313 * t := by
    rw [div_le_iff₀ (mul_pos (by norm_num) T.hp)]
    linarith only [T.hl]
  have mid : M * (2 * (T.p + T.h) + (T.d - 1)) ≤ 0.674 * 9.12 * t := by
    apply le_of_mul_le_mul_right _ tp
    linarith only [mu', mul_le_mul_of_nonneg_left
      (show (2 * (T.p + T.h) + (T.d - 1)) * t ≤ 9.12 by linarith only [T.ku,T.du])
      (Nat.cast_nonneg M)]
  dsimp only [B]
  linarith only [loss, leading T big (Nat.cast_nonneg _) bu bz, mu, mid, ip, ih, t2, big]

end SquarePacking.WastedSpace.CompressionAngles.Explicit
