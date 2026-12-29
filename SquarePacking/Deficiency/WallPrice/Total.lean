module

public import SquarePacking.Deficiency.WallPrice.Account
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Error from projecting one physical wall

Use the full high and transverse costs of the assigned wall.
The excess vanishes with the cutoff, uniformly in the sample. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Charging

variable {ι α : Type} {tile : ι → UnitSquare} {δ W μ : ℝ} {I : Finset ℤ}
    {Q : ↥I → Tube tile δ} {T : ↥I → Work} {q w : Point → ℝ≥0∞}
    {y t s h E C : ℝ} {H : ℝ≥0∞}
    {J : Finset α} {S : α → Set ℝ}

private theorem overhead {x z v : ℝ≥0∞} (ns : 0 ≤ s) (nc : 0 ≤ C)
    (main : x + z ≤ H) (cost : H ≤ 5) (aux : v ≤ 12 * ENNReal.ofReal C) :
    x + ENNReal.ofReal (1 + 2 * s) * z + ENNReal.ofReal (104 * s) * v ≤
      H + ENNReal.ofReal (s * (10 + 1248 * C)) := by
  have small : z ≤ 5 := le_trans (le_add_self) (main.trans cost)
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul,
    one_mul, ← add_assoc, add_assoc (x + z)]
  apply add_le_add main
  refine (add_le_add (mul_le_mul_right small _) (mul_le_mul_right aux _)).trans_eq ?_
  rw [ENNReal.ofReal_mul ns, ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1248),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 104),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num
  ring

theorem project_budget (mq : Measurable q) (mw : Measurable w)
    (disj : (J : Set α).PairwiseDisjoint S) (ms : ∀ i ∈ J, MeasurableSet (S i))
    (a : α → ℝ) (R : ℝ) (ns : 0 ≤ s) (pe : 0 < E) (nc : 0 ≤ C)
    (aux : (∫⁻ p, w p) ≤ ENNReal.ofReal (C * E))
    (cost : H ≤ 5) (B : Set ℝ) (inside : ∀ i ∈ J, S i ⊆ B)
    (main : 2 * (WallPeaks.high Q T W μ y t B / ENNReal.ofReal E) +
      ((2 * ∫⁻ z in Icc y t ×ˢ B, q z) / ENNReal.ofReal (h * E)) ≤ H) :
    project (account Q T W μ q w s h E y t) J S a R univ ≤
      H + ENNReal.ofReal (s * (10 + 1248 * C)) := by
  rw [project_total disj ms]
  apply (lintegral_mono_set (show (⋃ i ∈ J, S i) ⊆ B from
    iUnion₂_subset inside)).trans
  rw [account_exact Q T mq mw]
  apply overhead ns nc main cost
  have mass := (setLIntegral_le_lintegral (Icc y t ×ˢ B) w).trans aux
  rw [ENNReal.ofReal_mul nc] at mass
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr pe).ne'
    ENNReal.ofReal_ne_top).mpr
  rw [mul_assoc]
  exact mul_le_mul_right mass _

end SquarePacking.Deficiency.WallPrice
