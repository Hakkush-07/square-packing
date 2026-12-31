module

public import SquarePacking.SquareCovering.Sharp.StraightFlat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A power choice for the travel interval, section cutoff and mass allowance -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {x A W C D L : ℝ}

theorem power_mono (hx : 1 ≤ x) {i j : ℕ} (ij : i ≤ j) : x ^ i ≤ x ^ j :=
  pow_le_pow_right₀ hx ij

theorem column_room (hx : 2 ≤ x) :
    1 / x ^ 26 ≤ 1 / 16 ∧ x ^ 68 / 2 + 100 / (1 / x ^ 48) + x ^ 21 ≤ x ^ 68 := by
  have h := power_mono (show 1 ≤ x by linarith) (by decide : 21 ≤ 48)
  have a : (2 : ℝ) ^ 26 ≤ x ^ 26 := pow_le_pow_left₀ (by norm_num) hx _
  have b : (2 : ℝ) ^ 20 ≤ x ^ 20 := pow_le_pow_left₀ (by norm_num) hx _
  refine ⟨one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
  rw [div_div_eq_mul_div, div_one, show (68 : ℕ) = 48 + 20 by decide, pow_add]
  linarith only [h, mul_le_mul_of_nonneg_left (show 202 ≤ x ^ 20 by linarith)
    (show 0 ≤ x ^ 48 by positivity)]

def flatFactor (C A : ℝ) :=
  800 + 40000 * (1 + 2 * Real.pi * (C + 400)) + 2 * (diskArea 12).toReal * A

theorem column_flat_cost (hx : 1 ≤ x) (pa : 0 < A) (nc : 0 ≤ C) (up : D ≤ A * x ^ 72) :
    (1 / x ^ 48) ^ 2 * (flatError C (100 / (1 / x ^ 48)) (1 / x ^ 26) (x ^ 21) +
      2 * ((diskArea 12).toReal * D)) ≤ flatFactor C A / x := by
  have px : 0 < x := by linarith
  have inv (i : ℕ) (hi : 1 ≤ i) : 1 / x ^ i ≤ 1 / x :=
    one_div_le_one_div_of_le px (by simpa using power_mono hx hi)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left up ENNReal.toReal_nonneg)
    (by norm_num))) (sq_nonneg _))
  calc
    _ = 800 * (1 / x) + 40000 * (1 / x ^ 26 + 2 * Real.pi *
        (C * (1 / x ^ 5) + 400 * (1 / x ^ 4))) +
        2 * (diskArea 12).toReal * A * (1 / x ^ 24) := by unfold flatError; field_simp; ring
    _ ≤ 800 * (1 / x) + 40000 * (1 / x + 2 * Real.pi *
        (C * (1 / x) + 400 * (1 / x))) + 2 * (diskArea 12).toReal * A * (1 / x) := by
      have aux {a b c : ℝ} (n : 0 ≤ a) (le : b ≤ c) := mul_le_mul_of_nonneg_left le n
      exact add_le_add (add_le_add le_rfl (aux (by positivity) (add_le_add (inv 26 (by decide))
        (aux (by positivity) (add_le_add (aux nc (inv 5 (by decide)))
          (aux (by positivity) (inv 4 (by decide))))))))
        (aux (by positivity) (inv 24 (by decide)))
    _ = _ := by unfold flatFactor; ring

theorem column_speed_cost (hx : 1 ≤ x) (pc : 0 < C) (hl : 0 ≤ L)
    (lb : x ^ 36 ≤ W) (size : L ≤ W * x ^ 48) :
    5 * L ^ 2 * (1 / x ^ 32) ^ 2 + C * (W ^ 2 / (1 / x ^ 32) + W) ≤
      (5 + 2 * C) * W ^ 2 * x ^ 32 := by
  have px : 0 < x := by linarith
  have big := (one_le_pow₀ hx (n := 36)).trans lb
  have pw : 0 < W := by linarith
  have le : W ≤ W ^ 2 * x ^ 32 :=
    (le_self_pow₀ big (by decide : (2 : ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hx))
  have eq : 5 * (W * x ^ 48) ^ 2 * (1 / x ^ 32) ^ 2 = 5 * W ^ 2 * x ^ 32 := by
    field_simp
  rw [div_div_eq_mul_div, div_one]
  linarith only [eq, mul_le_mul_of_nonneg_left le pc.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl size 2)
      (by norm_num : (0 : ℝ) ≤ 5)) (sq_nonneg (1 / x ^ 32))]

def columnFactor (C A : ℝ) := 3 * transportFactor + 4 * (5 + 2 * C) * A + 2

theorem column_width (hx : 1 ≤ x) (pa : 0 < A) (pc : 0 < C) (dw : D ≤ W)
    (lb : x ^ 36 ≤ W) (up : W ≤ A * x ^ 72) :
    straightLoss D ((5 + 2 * C) * W ^ 2 * x ^ 32) (x ^ 68) (x ^ 21) (1 / x ^ 26) ≤
      columnFactor C A * W * x ^ 47 := by
  have px : 0 < x := by linarith
  have pw := lt_of_lt_of_le (show 0 < x ^ 36 by positivity) lb
  have pt := transportFactor_pos
  have a : W ^ 2 / x ^ 36 ≤ A * W * x ^ 47 := by
    rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_add]
    rw [sq, mul_comm A, mul_assoc]
    exact mul_le_mul_of_nonneg_left (up.trans (mul_le_mul_of_nonneg_left
      (power_mono hx (by decide)) pa.le)) pw.le
  have b : x ^ 68 ≤ W * x ^ 47 :=
    (power_mono hx (show 68 ≤ 36 + 47 by decide)).trans
      ((pow_add ..).trans_le (mul_le_mul_of_nonneg_right lb (by positivity)))
  have eq : straightLoss D ((5 + 2 * C) * W ^ 2 * x ^ 32) (x ^ 68) (x ^ 21) (1 / x ^ 26) =
      transportFactor * D * x ^ 26 + 2 * transportFactor * D * x ^ 47 +
      4 * (5 + 2 * C) * (W ^ 2 / x ^ 36) + 2 * x ^ 68 := by
    unfold straightLoss windowLoss
    field_simp
  rw [eq]
  unfold columnFactor
  linarith only [b, mul_le_mul_of_nonneg_left a (show 0 ≤ 4 * (5 + 2 * C) by positivity),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dw pt.le)
      (show 0 ≤ x ^ 47 by positivity),
    mul_le_mul_of_nonneg_left (mul_le_mul dw (power_mono hx (by decide : 26 ≤ 47))
      (by positivity) pw.le) pt.le]

end SquarePacking.SquareCovering.Sharp
