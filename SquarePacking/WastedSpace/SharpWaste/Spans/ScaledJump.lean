module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ScaledCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Express the return charge in units of the shift times waste

The bound on the field cutoff is used in both the rate and the
endpoint price. The leading term is the physical return divided by two.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {x s B T η σ Z k C U M N : ℝ}

variable (px : 0 < x) (ps : 0 < s) (nb : 0 ≤ B) (pt : 0 < T) (ph : 0 < η)
    (ns : 0 ≤ σ) (nz : 0 ≤ Z) (nk : 0 ≤ k) (nc : 0 ≤ C) (nu : 0 ≤ U)
    (nm : 0 ≤ M) (nn : 0 ≤ N)

include px ps nb pt ph ns nz nk nc nu nm nn

set_option maxHeartbeats 1200000 in
-- Normalize all the area and flux terms in a single polynomial identity.
theorem jump_scale :
    jumpBudget x (s * x ^ 12) B T η σ Z k (1 / x) C U s (M * x ^ 18)
      (ENNReal.ofReal (N * x ^ 18)) =
      2 * ENNReal.ofReal (s * x ^ 30 * scaledJump (1 / x) s B T η
        (4 * σ / η ^ 2) Z k C U M N) := by
  have l := lineFactor_pos
  have f := fluxFactor_pos
  have j := scaledJump_nn (by positivity : 0 ≤ 1 / x) ps nb pt ph
    (by positivity : 0 ≤ 4 * σ / η ^ 2) nz nk nc nu nm nn
  unfold jumpBudget densityPrice ratePrice endpointPrice highPrice
  simp (disch := positivity) only [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add]
  congr 1
  unfold scaledJump scaledRate scaledEndpoint scaledArea
  field_simp
  ring

theorem jump_scale_le {δ waste : ℝ} {mass L : ℝ≥0∞}
    (hd : δ ≤ 1 / x) (low : waste ≤ M * x ^ 18)
    (equal : mass = ENNReal.ofReal (N * x ^ 18))
    (le : 2 * L ≤ jumpBudget x (s * x ^ 12) B T η σ Z k δ C U s waste mass) :
    L ≤ ENNReal.ofReal (s * x ^ 30 * scaledJump (1 / x) s B T η
      (4 * σ / η ^ 2) Z k C U M N) := by
  have l := lineFactor_pos
  have f := fluxFactor_pos
  have bound := jump_scale px ps nb pt ph ns nz nk nc nu nm nn
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp
  rw [← bound]
  apply le.trans
  rw [equal]
  unfold jumpBudget densityPrice ratePrice endpointPrice highPrice
  dsimp only
  gcongr

end SquarePacking.WastedSpace.SharpWaste.Spans
