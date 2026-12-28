module

public import SquarePacking.Deficiency.Thresholds.Basic
public import SquarePacking.WastedSpace.CompressionAngles.Explicit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inverting the three-orientation compression bound -/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Thresholds

/-- At the first guaranteed side at least d+1 deletions are needed.
This gives two lower bounds without hypotheses on other constructions. -/
theorem three_lower (d : ℕ) :
    max ⌈(((d : ℝ) + 1) / 20) ^ (5 / 2 : ℝ)⌉₊
      ⌈((Real.sqrt (675 ^ 2 + 9525 * (d + 1 : ℝ)) - 675) / 381) ^ 5⌉₊ ≤
        deletionThreshold d := by
  let m := deletionThreshold d
  have atStart : d + 1 ≤ packingDeficiency m := by
    rw [packingDeficiency_eq_cStar_add_one (spec d).1]
    exact Nat.succ_le_succ ((spec d).2 _ le_rfl)
  obtain ⟨_, _, P, lp, lt, _, loss⟩ :=
    WastedSpace.CompressionAngles.three_explicit (k := m) (spec d).1
  have hn := P.card_le_strictPackingNumber lp lt
  rw [Fintype.card_fin] at hn
  have lower := (Nat.cast_le (α := ℝ)).mpr atStart
  rw [Nat.cast_add_one, packingDeficiency_real] at lower
  obtain ⟨a,b⟩ := le_min_iff.mp
    (lower.trans ((sub_le_sub_left (Nat.cast_le.mpr hn) _).trans loss))
  rw [max_le_iff, Nat.ceil_le, Nat.ceil_le]
  constructor
  · have eq : ((m : ℝ) ^ (2 / 5 : ℝ)) ^ (5 / 2 : ℝ) = m := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    exact (Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ (by norm_num : (0 : ℝ) < 20)).mpr (by linarith only [a]
        : (d : ℝ) + 1 ≤ (m : ℝ) ^ (2 / 5 : ℝ) * 20))
      (by norm_num : (0 : ℝ) ≤ 5 / 2)).trans_eq eq
  · let t := (m : ℝ) ^ (1 / 5 : ℝ)
    have tp : 0 ≤ t := by unfold t; positivity
    have sq : (m : ℝ) ^ (2 / 5 : ℝ) = t ^ 2 := by
      unfold t
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have fifth : t ^ 5 = (m : ℝ) := by
      unfold t
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    rw [sq] at b
    have l : 675 ≤ Real.sqrt (675 ^ 2 + 9525 * (d + 1 : ℝ)) :=
      Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have u : Real.sqrt (675 ^ 2 + 9525 * (d + 1 : ℝ)) ≤ 381 * t + 675 := by
      apply Real.sqrt_le_iff.mpr
      change (d : ℝ) + 1 ≤ 15.24 * t ^ 2 + 54 * t at b
      exact ⟨by positivity, by linarith only [b]⟩
    have p : (0 : ℝ) < 381 := by norm_num
    have le := (div_le_iff₀ p).mpr ((sub_le_iff_le_add.mpr u).trans_eq (mul_comm 381 t))
    exact (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr l) p.le) le 5).trans_eq fifth

end SquarePacking.Deficiency.Thresholds
