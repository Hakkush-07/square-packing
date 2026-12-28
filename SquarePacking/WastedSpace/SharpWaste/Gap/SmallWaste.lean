module

public import SquarePacking.WastedSpace.SharpWaste.Gap.WasteLoss
import Mathlib.Tactic.Ring

/-! # Negligible local waste from small deviations
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool}
    {p q σ S η : ℝ}

variable {w ε ζ θ : ℝ}

private theorem small_sum {U E : ℝ≥0∞} {c b : Bool → ℝ≥0∞} {l w σ : ℝ}
    (ns : 0 ≤ σ) (pw : 0 < w)
    (bound : ENNReal.ofReal w * U ≤ ENNReal.ofReal w * ENNReal.ofReal (9 * σ * l) +
      ENNReal.ofReal (2 + σ) * ∑ j, (2 * c j + E + ENNReal.ofReal w * b j))
    (nt : 0 ≤ θ) (nl : 0 ≤ l)
    (osc : ∀ j, c j ≤ ENNReal.ofReal w * ENNReal.ofReal (θ * l))
    (loss : E ≤ ENNReal.ofReal w * ENNReal.ofReal (θ * l))
    (low : ∀ j, b j ≤ ENNReal.ofReal (θ * l)) :
    U ≤ ENNReal.ofReal ((9 * σ + 8 * (2 + σ) * θ) * l) := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pw).ne'
    ENNReal.ofReal_ne_top).mp
  have bill := Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) (fun j _ =>
    add_le_add (add_le_add (mul_le_mul_right (osc j) 2) loss)
      (mul_le_mul_right (low j) (ENNReal.ofReal w)))
  apply (bound.trans (add_le_add le_rfl (mul_le_mul_right bill _))).trans
  rw [Fintype.sum_bool,add_mul (9 * σ),ENNReal.ofReal_add
    (by positivity : 0 ≤ 9 * σ * l) (by positivity),
    show 8 * (2 + σ) * θ * l = 8 * ((2 + σ) * (θ * l)) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 + σ)]
  norm_num
  exact le_of_eq (by ring)

/-- The finite small-error form of the local waste estimate (10). The
conclusion is uniform over all covered sets and all four reference values.
The relative bound tends to zero as the tolerances σ and θ tend to zero. -/
theorem RunBudget.small_waste (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (ns : 0 ≤ σ) (sep : 2 * (q * (1 / x ^ 6)) < p) (pw : 0 < w)
    (lower : ∀ j, longFloor p q x w S η ε ≤ longDifference f R j p q w ∧
      restartFloor p q x w S η ζ ≤ restartDifference f R j p q w)
    (U : Set Point) (mu : MeasurableSet U)
    (empty : U ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ)
    {ι : Type} (I : Finset ι) (a t d : Bool → ι → ℝ)
    (cover : ∀ j, BoxCover j (marginRegion x U) I (a j) (t j) (d j)) (v z : Bool → ℝ)
    (nt : 0 ≤ θ)
    (osc : ∀ j, deviation f R j p q w U (v j) (z j) ≤
      ENNReal.ofReal w * ENNReal.ofReal (θ * L ^ (3 / 5 : ℝ)))
    (loss : fieldLoss x p q w S η ε ζ ≤ ENNReal.ofReal w * ENNReal.ofReal (θ * L ^ (3 / 5 : ℝ)))
    (low : ∀ j, boxBill P δ x p σ j I (d j) ≤ ENNReal.ofReal (θ * L ^ (3 / 5 : ℝ))) :
    volume U ≤ ENNReal.ofReal ((9 * σ + 8 * (2 + σ) * θ) * L ^ (3 / 5 : ℝ)) :=
  small_sum ns pw (budget.local_waste hl hp cap ns sep pw lower U mu empty I a t d cover v z)
    nt (Real.rpow_nonneg hl _) osc loss low

end SquarePacking.WastedSpace.SharpWaste.Gap
