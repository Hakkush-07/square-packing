module

public import SquarePacking.WastedSpace.SharpWaste.Gap.UnionPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A phase-scale estimate for the running unions of all growth blocks -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q S σ η y B H τ : ℝ} {T : Set ℝ}
variable {side : Bool} {l u t short E v e rate b allowance : ℝ} {g stride m : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R j side p q y l u B H τ t short S η E g stride m v e rate b allowance ok)

/-- The bound is uniform in the number of ordinary observations per
block. The area term is weighted by the actual high clock speed. -/
theorem BandMesh.expansion_budget {a err speed radius width : ℝ} {d : ℕ} {U : Set ℝ}
    (pair : TransversePair (f (!j)).flow (f j).flow) (pg : 0 < g) (hy : y ∈ Icc 0 L)
    (board : Icc 0 L ⊆ Icc s r) (size : |stride * v| ≤ radius)
    (test : ∀ z, ok z → FlightTest (f (!j)).flow (f j).flow r y radius speed (x ^ 11) width U z)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (ne : 0 ≤ err)
    (pd : 0 < d) (wide : 2 * (d * a) ≤ x)
    (step : |stride * v| = x ^ 12 / (d * a))
    (frac : stride / (m : ℝ) = 1 / d)
    (scale : rate = a / x ^ 12) (len : b = g / (d : ℝ))
    (sb : b ≤ 1) (fine : 1 / (d : ℝ) ≤ b ^ 3) (half : 1 / (d : ℝ) ≤ 1 / 2)
    (flux : 24 * g * (∫⁻ t, lineFlux ((axis (!j)).sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) t) ≤ ENNReal.ofReal (err * x ^ 24))
    (base : Msh.blockHistory ≤ ENNReal.ofReal (2 * err * x ^ 36)) :
    ENNReal.ofReal (1 - cos p) * Msh.expanding ≤
      ENNReal.ofReal (unionPrice a S b err * x ^ 24) := by
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have pr : 0 < rate := by rw [scale]; positivity
  have paid := (Msh.mesh.estimates pb sb (by positivity) (by positivity)
    (frac.trans_le half) (frac.trans_le fine)).1
  apply (Msh.union_history pair pg hy board size test).trans
  refine union_price px pa ps.le ne pb sb (ENNReal.ofReal_le_ofReal (high_rate px pa pp tilt))
    ?_ (ENNReal.ofReal_le_ofReal (by rwa [← scale])) flux base
  rw [step,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),len]
  exact ENNReal.ofReal_le_ofReal (block_duration px pa pd wide)

end SquarePacking.WastedSpace.SharpWaste.Gap
