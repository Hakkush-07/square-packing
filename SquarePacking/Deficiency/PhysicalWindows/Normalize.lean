module

public import SquarePacking.Deficiency.PhysicalWindows.Measured
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalization by the full long width and by the packing waste bound -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {α ι : Type} [Fintype α] {tile : ι → UnitSquare} {δ : ℝ}
    {R : α → Work}
    {l r U H W M cap ν μ E c m : ℝ}

/-- The sum L + B + 𝒯 before division by E. All three bands use the
nominal width W of the retained cell. -/
def longitudinal (T : α → Tube tile δ) (R : α → Work) (W ν μ : ℝ) :=
  ∑ i, ENNReal.ofReal W * (bands (T i) (R i) ν μ / ENNReal.ofReal (T i).M)

/-- Twice the long variation plus the total mass of the two
transverse measures. Here E may be any positive upper bound on waste. -/
def budget (T : α → Tube tile δ) (R : α → Work)
    (S : TransportDirection → Point → Tube tile δ) (l r W U H M cap ν μ E : ℝ) :=
  2 * (longitudinal T R W ν μ + transverseCost T S l r U H M cap) / ENNReal.ofReal E

theorem normalized {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}
    {T : α → Tube P.pinwheelCompletion δ} {S : TransportDirection → Point →
      Tube P.pinwheelCompletion δ} {q : ℕ} {Z price ε : ℝ}
    (pc : 0 < c) (pw : 0 < W) (pq : 0 < q) (pE : 0 < E)
    (waste : P.waste ≤ E) (nw : 0 ≤ P.waste) (pZ : 0 < Z) (price0 : 0 ≤ price)
    (mass : ∀ i, c * W ≤ (T i).M) (weight : c ≤ m)
    (rate : 2 * (price + 2 * Z * densityFactor / q) ≤ c * (4 + ε))
    (cost : longCost T R ν μ + ENNReal.ofReal m * transverseCost T S l r U H M cap ≤
      ENNReal.ofReal (price * P.waste) +
        ENNReal.ofReal (2 * Z * densityFactor * P.waste) / q) :
    budget T R S l r W U H M cap ν μ E ≤ ENNReal.ofReal (4 + ε) := by
  have nd := density_nn
  have long : ENNReal.ofReal c * longitudinal T R W ν μ ≤ longCost T R ν μ := by
    unfold longitudinal longCost
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have nz : ENNReal.ofReal (T i).M ≠ 0 := by
      have h := lt_of_lt_of_le (mul_pos pc pw) (mass i)
      positivity
    rw [← mul_assoc, ← ENNReal.ofReal_mul pc.le]
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mass i)) _).trans_eq
      (ENNReal.mul_div_cancel nz ENNReal.ofReal_ne_top)
  have nc : ENNReal.ofReal c ≠ 0 := by positivity
  have ne : ENNReal.ofReal E ≠ 0 := by positivity
  have h := (add_le_add long (mul_le_mul_left (ENNReal.ofReal_le_ofReal weight)
    (transverseCost T S l r U H M cap))).trans cost
  rw [← mul_add] at h
  unfold budget
  apply (ENNReal.div_le_iff ne ENNReal.ofReal_ne_top).mpr
  apply (ENNReal.mul_le_mul_iff_right nc ENNReal.ofReal_ne_top).mp
  rw [mul_left_comm]
  apply (mul_le_mul_right h 2).trans
  have rate' : 2 * (price * P.waste + 2 * Z * densityFactor * P.waste / q) ≤
      c * (4 + ε) * E := by
    apply le_trans _ (mul_le_mul_of_nonneg_right rate pE.le)
    rw [mul_assoc (2 : ℝ) (price + _) E, add_mul, div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left waste price0)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left waste (by positivity))
        (by positivity))) (by norm_num)
  have h' := ENNReal.ofReal_le_ofReal rate'
  rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, mul_assoc c, ENNReal.ofReal_mul pc.le,
    ENNReal.ofReal_mul' pE.le] at h'

end SquarePacking.Deficiency.PhysicalWindows
