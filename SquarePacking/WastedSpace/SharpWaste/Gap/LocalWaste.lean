module

public import SquarePacking.WastedSpace.SharpWaste.Gap.WasteBoxes
public import SquarePacking.WastedSpace.SharpWaste.Gap.RestartRuns
import Mathlib.Tactic.Ring

/-! # A local waste test on the same four profiles

Multiply through by the step so that the two integrated differences and
the loss from the entering labels have the same units.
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

variable {w ε ζ : ℝ}

def deviation (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p q w : ℝ) (U : Set Point) (a b : ℝ) :=
  let c := q * (1 / x ^ 6)
  let V := Metric.cthickening w (marginRegion x U)
  (∫⁻ z in V, ENNReal.ofReal |longField f R j p c (1 / x ^ 7) z - a|) +
    (∫⁻ z in V, ENNReal.ofReal |restartField (windows f) R (long f) (axis j) p c z - b|)

/-- The defect is independent of the observation region and of the
chosen reference values. Both subtractions are in the nonnegative reals. -/
def fieldLoss (x p q w S η ε ζ : ℝ) :=
  let c := q * (1 / x ^ 6)
  let cap := ENNReal.ofReal ((4 * (S * x ^ 24) + η * x ^ 24) * (p - 2 * c))
  (ENNReal.ofReal w * (ENNReal.ofReal (1 + 1 / x ^ 5) * cap) - longFloor p q x w S η ε) +
    (ENNReal.ofReal w * cap - restartFloor p q x w S η ζ)

private theorem local_pair {ν₁ ν₂ : Measure Point}
    (pair : FieldPair f R j p q S η ν₁ ν₂) (pw : 0 < w)
    (lo : longFloor p q x w S η ε ≤ longDifference f R j p q w)
    (hi : restartFloor p q x w S η ζ ≤ restartDifference f R j p q w)
    (U : Set Point) (a b : ℝ) :
    ENNReal.ofReal w * (ν₁ (marginRegion x U) + ν₂ (marginRegion x U)) ≤
      2 * deviation f R j p q w U a b + fieldLoss x p q w S η ε ζ := by
  obtain ⟨cap₁,cap₂,left,right⟩ := pair
  have one := (left.2.2 w).2
  have two := (right.2.2 w).2
  rw [abs_of_pos pw] at one two
  have test₁ := (mul_le_mul_right cap₁ (ENNReal.ofReal w)).trans
    ((le_add_tsub ..).trans (add_le_add lo le_rfl))
  have test₂ := (mul_le_mul_right cap₂ (ENNReal.ofReal w)).trans
    ((le_add_tsub ..).trans (add_le_add hi le_rfl))
  have closed : IsClosed (marginRegion x U) := Metric.isClosed_cthickening
  rw [mul_add,deviation,mul_add,fieldLoss,add_add_add_comm]
  exact add_le_add (one _ test₁ _ closed.measurableSet a) (two _ test₂ _ closed.measurableSet b)

/-- The finite local payment inequality. A single cover may serve any
number of regions with the same pair of reference values in each direction.
The high profiles are tested on the enlargement by 3x² + 3 and then w. -/
theorem RunBudget.local_waste (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (ns : 0 ≤ σ) (sep : 2 * (q * (1 / x ^ 6)) < p) (pw : 0 < w)
    (lower : ∀ j, longFloor p q x w S η ε ≤ longDifference f R j p q w ∧
      restartFloor p q x w S η ζ ≤ restartDifference f R j p q w)
    (U : Set Point) (mu : MeasurableSet U)
    (empty : U ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ)
    {ι : Type} (I : Finset ι) (a t d : Bool → ι → ℝ)
    (cover : ∀ j, BoxCover j (marginRegion x U) I (a j) (t j) (d j)) (v z : Bool → ℝ) :
    ENNReal.ofReal w * volume U ≤
      ENNReal.ofReal w * ENNReal.ofReal (9 * σ * L ^ (3 / 5 : ℝ)) +
      ENNReal.ofReal (2 + σ) * ∑ j,
        (2 * deviation f R j p q w U (v j) (z j) + fieldLoss x p q w S η ε ζ +
          ENNReal.ofReal w * boxBill P δ x p σ j I (d j)) := by
  obtain ⟨ν₁,ν₂,pair,charge⟩ := budget.waste_boxes hl hp cap ns sep
  apply (mul_le_mul_right (charge U mu empty I a t d cover) (ENNReal.ofReal w)).trans
  rw [mul_add,mul_left_comm (ENNReal.ofReal w) (ENNReal.ofReal (2 + σ)),Finset.mul_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro j _
  rw [add_right_comm (ν₁ j _),mul_add]
  exact add_le_add (local_pair (pair j) pw (lower j).1 (lower j).2 U (v j) (z j)) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
