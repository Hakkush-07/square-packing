module

public import SquarePacking.Deficiency.WallAllocation.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One simultaneous allocation of the W13 budget

List the bottom, top, left and right walls in this order.
The two time cuts need not be at the numerical midlines. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Spans Charging PhysicalWindows

variable {n : ℕ} {L l r δ W U Y e α β K J A ρ ξ D b γ η : ℝ}
    {P : Packing (Fin n) L L} {F : Flows P.pinwheelCompletion δ l}
    {I I' : Finset ℤ} {V : ↥I → Tube P.pinwheelCompletion δ}
    {H : ↥I' → Tube P.pinwheelCompletion δ} {R : (↥I ⊕ ↥I') → Work}

/-- Reassemble the two axis estimates with the middle terms
exchanged. This leaves the budgets for the opposite walls separate. -/
theorem four_cost
    (v : Grid (F .vertical) r W U Y e α β K J A ρ ξ D b γ I V)
    (u : Grid (F .horizontal) r W U Y e α β K J A ρ ξ D b γ I' H)
    (data : profiles (Sum.elim V H) R l r K ρ η) (early : l ≤ -10) (late : L + 10 ≤ r)
    {x y E h : ℝ} (cx : x ∈ Icc (-5) (L + 5)) (cy : y ∈ Icc (-5) (L + 5))
    (ph : 0 < h) (pe : 0 < E) {X Y' : Set ℝ} (mx : MeasurableSet X) (my : MeasurableSet Y')
    (T : TransportDirection → Point → Tube P.pinwheelCompletion δ) (M cap ν μ : ℝ) :
    let S := Sum.elim V H
    let Rv := R ∘ Sum.inl
    let Rh := R ∘ Sum.inr
    let q := response S T l r U M cap
    let lowPart := ![low H Rh W ν (-5) (L + 5) Y', low H Rh W ν (-5) (L + 5) Y'ᶜ,
      low V Rv W ν (-5) (L + 5) X, low V Rv W ν (-5) (L + 5) Xᶜ]
    let midPart := ![middle V Rv W ν μ (-5) y, middle V Rv W ν μ y (L + 5),
      middle H Rh W ν μ (-5) x, middle H Rh W ν μ x (L + 5)]
    let highPart := ![remainder H Rh W μ (-5) (L + 5) h E (q .vertical) Y',
      remainder H Rh W μ (-5) (L + 5) h E (q .vertical) Y'ᶜ,
      remainder V Rv W μ (-5) (L + 5) h E (q .horizontal) X,
      remainder V Rv W μ (-5) (L + 5) h E (q .horizontal) Xᶜ]
    ∑ i : Fin 4, (2 * (lowPart i / ENNReal.ofReal E) +
      2 * (midPart i / ENNReal.ofReal E) + highPart i) ≤
        budget S R T l r W U h M cap ν μ E := by
  intro S Rv Rh q lowPart midPart highPart
  have span (i) : Icc (-5 : ℝ) (L + 5) ⊆ Icc (R i).first (R i).last := by
    obtain ⟨first, last, _⟩ := data i
    exact Icc_subset_Icc (by linarith only [first.2, early]) (by linarith only [last.1, late])
  have av := axis_cost V Rv (fun i => (v.tube i).scaled.weight.pos)
    (fun i => (v.tube i).slope) (fun i => span (.inl i)) cy.1 cy.2 W ν μ ph pe (q .horizontal) mx
  have ah := axis_cost H Rh (fun i => (u.tube i).scaled.weight.pos)
    (fun i => (u.tube i).slope) (fun i => span (.inr i)) cx.1 cx.2 W ν μ ph pe (q .vertical) my
  have longs : longitudinal S R W ν μ =
      longitudinal V Rv W ν μ + longitudinal H Rh W ν μ := by
    unfold longitudinal
    rw [Fintype.sum_sum_type]
    rfl
  rw [Fin.sum_univ_four]
  refine le_trans ?_ ((add_le_add av ah).trans_eq ?_)
  · simp only [lowPart, midPart, highPart, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact le_of_eq (by ac_rfl)
  · rw [budget, longs]
    unfold transverseCost q
    simp only [div_eq_mul_inv]
    ring

end SquarePacking.Deficiency.WallAllocation
