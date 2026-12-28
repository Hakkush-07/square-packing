module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Accumulated history error in units of the return length times the band width -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {x a S A τ V : ℝ} {d k N : ℕ}

def historyFactor (A S : ℝ) := A + 4 * (2 * A + 1 + 8 * S)

theorem history_nodes (px : 0 < x) (pa : 0 < a) (pk : 0 < k) (pd : 0 < d)
    (time : τ ≤ 1 / ((k * d : ℕ) * a))
    (count : N * (k / ((k * d : ℕ) : ℝ)) ≤ 2 * (a / x ^ 12 * (S * x ^ 24))) :
    N * (τ * x ^ 12) ≤ 2 * S * x ^ 24 := by
  have eq : (k : ℝ) / (k * (d : ℝ)) = 1 / d := by field_simp
  push_cast at count time
  rw [eq,show a / x ^ 12 * (S * x ^ 24) = a * S * x ^ 12 by field_simp] at count
  have le : τ ≤ 1 / (d * a) := time.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ k by exact_mod_cast pk) (Nat.cast_nonneg d)) pa.le))
  calc
    _ ≤ N * (1 / (d * a) * x ^ 12) := by gcongr
    _ = (N * (1 / (d : ℝ))) * (x ^ 12 / a) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ x ^ 12 / a)).trans_eq
      (by field_simp)

theorem history_price (hx : 1 ≤ x) (pa : 0 < a) (pd : 0 < d)
    (na : 0 ≤ A) (nt : 0 ≤ τ) (wide : 2 * (d * a) ≤ x)
    (count : N * (τ * x ^ 12) ≤ 2 * S * x ^ 24) :
    historyCost (2 * (x ^ 12 / (d * a) + 2 * x ^ 11)) (τ * x ^ 12) N
      (ENNReal.ofReal (A * x ^ 24)) (ENNReal.ofReal (x ^ 24)) ≤
      ENNReal.ofReal (historyFactor A S / (d * a) * x ^ 36) := by
  have px := zero_lt_one.trans_le hx
  have dur : 2 * x ^ 11 ≤ x ^ 12 / (d * a) := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [mul_le_mul_of_nonneg_right wide (pow_nonneg px.le 11)])
  have unit : 1 ≤ x ^ 12 / (d * a) :=
    le_trans (by linarith [one_le_pow₀ hx (n := 11)]) dur
  have area : A * x ^ 24 ≤ x ^ 12 / (d * a) * (A * x ^ 24) :=
    le_mul_of_one_le_left (by positivity) unit
  unfold historyCost
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_ofNat (n := 4)]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have sum : 2 * (A * x ^ 24) + x ^ 24 + N * (4 * (τ * x ^ 12)) ≤
      (2 * A + 1 + 8 * S) * x ^ 24 := by linarith only [count]
  apply (add_le_add area (mul_le_mul (by linarith only [dur] :
    2 * (x ^ 12 / (d * a) + 2 * x ^ 11) ≤ 4 * (x ^ 12 / (d * a)))
    sum (by positivity) (by positivity))).trans_eq
  unfold historyFactor
  ring

end SquarePacking.WastedSpace.SharpWaste.Gap
