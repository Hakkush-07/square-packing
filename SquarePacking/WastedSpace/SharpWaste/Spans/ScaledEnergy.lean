module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ScaledCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Express the path energy in the original energy unit

The second flatness tolerance is the square of the shift fraction.
The floor price is therefore allowed to be as large as one shift fraction.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {d u x s B size V M A P J : ℝ}

variable (px : 0 < x) (ps : 0 < s) (nb : 0 ≤ B) (ns : 0 ≤ size) (nv : 0 ≤ V)
    (nm : 0 ≤ M) (pa : 0 < A) (np : 0 ≤ P) (nj : 0 ≤ J) (pd : 0 < d) (nu : 0 ≤ u)

include px ps nb ns nv nm pa np nj pd nu

set_option maxHeartbeats 1600000 in
-- Collect the powers of the board scale from all three secant terms.
theorem energy_scale {peak : ℝ≥0∞} (eq : peak.toReal = P * x ^ 18) :
    separateBudget x (s * x ^ 12) (s * A) d u s B (s ^ 2) 1 (size / 4) s
      (M * x ^ 18) V peak (ENNReal.ofReal (s * x ^ 30 * J)) =
      ENNReal.ofReal (s * x ^ 12 * separateEnergy d u (1 / x) s B size V M A P J) := by
  have l := lineFactor_pos
  unfold separateBudget energyBill phaseFee
  rw [eq]
  simp (disch := positivity) only [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add]
  congr 1
  unfold separateEnergy profilePrice
  field_simp

theorem energy_scale_le {peak jump : ℝ≥0∞} (eq : peak.toReal = P * x ^ 18)
    {cost waste ξ σ η : ℝ} (hd : 4 * σ / η ^ 2 = size)
    (nw : 0 ≤ waste) (low : waste ≤ M * x ^ 18) (fee : ξ ≤ s)
    (le : ENNReal.ofReal (s * x ^ 12) * ENNReal.ofReal cost ≤
      separateBudget x (s * x ^ 12) (s * A) d u s B (s ^ 2) η σ ξ waste V peak jump)
    (limit : jump ≤ ENNReal.ofReal (s * x ^ 30 * J)) :
    cost ≤ separateEnergy d u (1 / x) s B size V M A P J := by
  have l := lineFactor_pos
  have pos : 0 ≤ separateEnergy d u (1 / x) s B size V M A P J := by
    unfold separateEnergy profilePrice
    positivity
  have h := energy_scale px ps nb ns nv nm pa np nj pd nu eq
  have a := mul_pos ps (pow_pos px 12)
  apply le_of_mul_le_mul_left _ a
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg a.le pos)).mp
  rw [ENNReal.ofReal_mul a.le,← h]
  apply le.trans
  unfold separateBudget
  rw [hd,show 4 * (size / 4) / (1:ℝ) ^ 2 = size by ring]
  dsimp only
  refine energyBill_mono le_rfl ?_ limit ?_ ?_ ?_ <;> gcongr

end SquarePacking.WastedSpace.SharpWaste.Spans
