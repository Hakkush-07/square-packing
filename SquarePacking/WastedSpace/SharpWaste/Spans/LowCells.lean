module

public import SquarePacking.WastedSpace.SharpWaste.Spans.GridCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The low variation charge on each grid cell

A cell pays half the low variation plus the floor. Integrating over
all its entering labels multiplies this price by its nominal width.
The floor is charged to the actual swept budget of the cell.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Joint

variable {ι : Type} {tile : ι → UnitSquare} {δ μ : ℝ}

def lowVariation (Q : Tube tile δ) (R : Work) (μ : ℝ) :=
  eVariationOn (fun t => min (Q.clipped R t) μ) univ

def cellCap (Q : Tube tile δ) (R : Work) (μ : ℝ) :=
  (lowVariation Q R μ).toReal / 2 + Q.floor / Q.M

theorem cap_nonneg {Q : Tube tile δ} (b : Q.Basic) (R : Work) (μ : ℝ) :
    0 ≤ cellCap Q R μ :=
  add_nonneg (div_nonneg ENNReal.toReal_nonneg (by norm_num))
    (div_nonneg b.floor b.weight.pos.le)

theorem cap_profile {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}
    {Q : Tube P.pinwheelCompletion δ} {R : Work}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (b : Q.Basic)
    (zero : Q.slope = 0) (fin : lowVariation Q R μ ≠ ∞)
    (small : cellCap Q R μ < μ) (t : ℝ) :
    uncut Q R t ≤ cellCap Q R μ := by
  have nn := cap_nonneg b R μ
  have less := (le_add_of_nonneg_right
    (div_nonneg b.floor b.weight.pos.le) : (lowVariation Q R μ).toReal / 2 ≤ _).trans_lt small
  refine cap_of_low hl hp hs b zero (nn.trans small.le) less ?_ (by positivity) t
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),ENNReal.ofReal_toReal fin]
  exact le_rfl

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    (f : ∀ j, Family P (axis j) s r δ W M e α β U N k K J A ρ ξ D h γ Z)

theorem grid_low (R : Index f → Work) (μ : ℝ) (j : Bool) :
    (∑ i : ↥(f j).grid, ENNReal.ofReal W *
      lowVariation ((f j).large i) (R ⟨j,.inl i⟩) μ) ≤
      baseCost (windows f) R (long f) W μ (axis j) := by
  apply grid_cost f j
  intro i
  rw [low,ite_eq_left (show long f ⟨j,.inl i⟩ = true from rfl)]
  rfl

theorem low_finite (R : Index f → Work) (j : Bool) (pw : 0 < W)
    (fin : baseCost (windows f) R (long f) W μ (axis j) ≠ ∞) (i : ↥(f j).grid) :
    lowVariation ((f j).large i) (R ⟨j,.inl i⟩) μ ≠ ∞ := by
  exact grid_finite pw (grid_low f R μ j) fin i

theorem cap_total (R : Index f → Work) (j : Bool) (hl : 0 ≤ L)
    (pw : 0 < W) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (fin : baseCost (windows f) R (long f) W μ (axis j) ≠ ∞) :
    (∑ i : ↥(f j).grid, W * cellCap ((f j).large i) (R ⟨j,.inl i⟩) μ) ≤
      (baseCost (windows f) R (long f) W μ (axis j)).toReal / 2 +
        2 * ξ * ((diskArea 200).toReal * P.waste) := by
  exact grid_caps f j hl pw sg nf (grid_low f R μ j) fin

end SquarePacking.WastedSpace.SharpWaste.Spans
