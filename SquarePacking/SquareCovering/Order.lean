module

public import SquarePacking.SquareCovering.Strict
public import SquarePacking.SquareCovering.Rigidity.TransportBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict enlargement, half-integer excess and stability of the inverse count -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

open Asymptotics

/-- The constant is uniform even when the positive increment tends
to zero arbitrarily fast and the angles are chosen afresh each time. -/
theorem extra_lower :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {b : ℕ∞}, 1 ≤ b →
      c * (k : ℝ) ^ (3 / 5 : ℝ) ≤ extra b k := by
  obtain ⟨c, hc, tail⟩ := excess_away_from_next_integer (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨M, hM⟩ := eventually_atTop.1 tail
  refine ⟨c, hc, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)] with k large b hb
  obtain ⟨L, gt, gap, le⟩ := small_enlargement hb k
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg k) gt.le
    (by norm_num : (0 : ℝ) ≤ 3 / 5)) hc.le).trans
      ((hM L (le_trans large gt.le) gap hb).trans le)

/-- Three orientations already attain the unrestricted order. -/
theorem extra_theta {b : ℕ∞} (hb : 3 ≤ b) :
    extra b =Θ[atTop] (fun k : ℕ => (k : ℝ) ^ (3 / 5 : ℝ)) := by
  have one : 1 ≤ b := le_trans (by norm_num) hb
  obtain ⟨c, hc, low⟩ := extra_lower
  refine ⟨extra_isBigO hb, isBigO_iff''.mpr ⟨c, hc, ?_⟩⟩
  filter_upwards [low] with k le
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (zero_le_one.trans (one_le_extra one k))]
  exact le one

/-- In particular the square-root prediction fails already for
unrestricted orientations. -/
theorem extra_not_sqrt {b : ℕ∞} (hb : 1 ≤ b) :
    ¬ extra b =O[atTop] (fun k : ℕ => √(k : ℝ)) := by
  obtain ⟨c, hc, tail⟩ := extra_lower
  rintro big
  obtain ⟨C, _, bound⟩ := big.exists_pos
  have lim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨k, large, le, pos, hi⟩ := ((lim.eventually (eventually_gt_atTop (C / c))).and
    (tail.and ((eventually_gt_atTop 0).and bound.bound))).exists
  have kp : 0 < (k : ℝ) := by exact_mod_cast pos
  change C / c < (k : ℝ) ^ (1 / 10 : ℝ) at large
  rw [div_lt_iff₀ hc] at large
  change ‖extra b k‖ ≤ C * ‖√(k : ℝ)‖ at hi
  rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_extra hb k)),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow] at hi
  have v := mul_lt_mul_of_pos_right large (by positivity : 0 < (k : ℝ) ^ (1 / 2 : ℝ))
  rw [mul_comm _ c, mul_assoc c, ← Real.rpow_add kp, show (1 / 10 + 1 / 2 : ℝ) = 3 / 5 by norm_num]
    at v
  exact v.not_ge ((le hb).trans hi)

/-- Even an unbounded number of extra tiles can leave the largest
coverable side unchanged. -/
theorem side_stable {b : ℕ∞} (hb : 1 ≤ b) {m : ℕ → ℕ}
    (hm : (fun k => (m k : ℝ)) =o[atTop] (fun k => (k : ℝ) ^ (3 / 5 : ℝ))) :
    ∀ᶠ k : ℕ in atTop, side b (k ^ 2 + m k) = k := by
  obtain ⟨c, hc, lower⟩ := extra_lower
  exact side_eq_of_littleO hc hb (lower.mono fun _ h => h hb) hm

theorem half_integer {b : ℕ∞} (hb : 3 ≤ b) :
    (fun k : ℕ => excess b ((k : ℝ) + 1 / 2)) =Θ[atTop]
      (fun k => (k : ℝ) ^ (3 / 5 : ℝ)) := by
  have one : 1 ≤ b := le_trans (by norm_num) hb
  obtain ⟨c, hc, tail⟩ := excess_away_from_next_integer (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨M, hM⟩ := eventually_atTop.1 tail
  constructor
  · apply IsBigO.of_bound (614400 * (2 : ℝ) ^ (3 / 5 : ℝ))
    filter_upwards [eventually_ge_atTop 1] with k hk
    have l : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Real.norm_of_nonneg (excess_nonneg one (by positivity)),
      Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.mul_rpow (by norm_num)
        (Nat.cast_nonneg k)]
    exact (excess_three_fifths_upper hb (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith)
        (by norm_num)) (by norm_num))
  · refine isBigO_iff''.mpr ⟨c, hc, ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop M)] with k large
    change M ≤ (k : ℝ) at large
    have step : (k : ℝ) + 1 ≤ ⌈(k : ℝ) + 1 / 2⌉₊ := by
      exact_mod_cast (show k + 1 ≤ ⌈(k : ℝ) + 1 / 2⌉₊ from Nat.lt_ceil.mpr (by linarith))
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (excess_nonneg one (by positivity))]
    apply le_trans _ (hM ((k : ℝ) + 1 / 2) (by linarith) (by linarith only [step]) one)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)) hc.le

end SquarePacking.SquareCovering
