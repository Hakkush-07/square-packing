module

public import SquarePacking.Deficiency.ColumnPitch.Charges
public import SquarePacking.Deficiency.ColumnPitch.Assembly
public import SquarePacking.Deficiency.ColumnPitch.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Numerical estimates for the data used by the ordered covering -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

variable {n k a h N : ℕ} {P : Packing (Fin n) k k}
  {D : Band P} {Y ζ Q T V J W : ℝ}

/-- Bounds supplied before the choice of weights or the split. The
phase error in excess of the inclination is summable on its own. -/
structure Bounds (L : StripCover.Layout k N) (τ r : ℕ → ℝ) (Q T V J W : ℝ) : Prop where
  magnitude : ∀ j < k, |L.F.b (j + 1)| = τ j
  phase : ∀ j < k, τ j ≤ r j
  angles : (∑ j ∈ Finset.range k, τ j ^ 2) ≤ Q
  travel : (∑ j ∈ Finset.range k, τ j) ≤ T
  spread : (∑ j ∈ Finset.range k, L.d j) ≤ V + Q
  pitch : (∑ j ∈ Finset.range k, (r j - τ j)) ≤ J
  faces : (∑ i ∈ Finset.range (k + 1), L.F.ε i) ≤ W

theorem Selection.bounds {R : D.Room a h N Y ζ} (S : Selection R)
    (mag : ∀ j < k, |D.b j| = D.τ j)
    (energy : D.energy ≤ Q) (total : D.total ≤ T) (osc : D.variation ≤ V)
    (cost : D.costBound ≤ J) (spare : D.reserve ζ ≤ W) :
    Bounds S.layout D.τ D.phaseError Q T V J W where
  magnitude j hj := by
    change |pad k D.b (j + 1)| = _
    rw [pad_eq hj, mag _ hj]
  phase j hj := le_add_of_nonneg_left (D.pitchError_nn hj)
  angles := energy
  travel := total
  spread := D.tilt_sum.le.trans (add_le_add osc energy)
  pitch := by
    apply le_trans _ (D.cost_sum.trans cost)
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Band.phaseError, add_sub_cancel_right]
    exact D.le_cost (Finset.mem_range.mp hj)
  faces := (D.allowance_sum ζ).trans spare

theorem Band.total_bound (energy : D.energy ≤ Q) : D.total ≤ Real.sqrt (k * Q) := by
  rw [← Real.sqrt_sq D.total_nn]
  exact Real.sqrt_le_sqrt (D.total_sq.trans
    (mul_le_mul_of_nonneg_left energy (Nat.cast_nonneg _)))

theorem Band.construct (D : Band P) (mag : ∀ j < k, |D.b j| = D.τ j)
    (energy : D.energy ≤ Q) (total : D.total ≤ T) (osc : D.variation ≤ V)
    (cost : D.costBound ≤ J) (spare : D.reserve ζ ≤ W)
    (lower : D.l + 2 ≤ a) (upper : (a : ℝ) + h + 1 ≤ D.u)
    (pos : 0 < ζ) (tiny : 42 * W ≤ 1)
    (bottom : D.l + 3 + (2 * T + 6 * W) ≤ Y)
    (top : Y + (2 * T + 6 * W) + N + 3 ≤ D.u) :
    ∃ L : StripCover.Layout k N, L.Matches P a h D.col D.τ D.phaseError ∧
      L.m = 4 * D.m ∧ L.B = 3 * D.B ∧ Bounds L D.τ D.phaseError Q T V J W := by
  have b : D.travelBound ζ ≤ 2 * T + 6 * W := by
    linarith only [D.travel_bound ζ, total, spare]
  have R : D.Room a h N Y ζ :=
    ⟨lower, upper, pos, D.all_small pos (by linarith only [tiny, spare]),
      by linarith only [bottom, b], by linarith only [top, b]⟩
  obtain ⟨S⟩ := R.select
  exact ⟨S.layout, S.physical, rfl, rfl, S.bounds mag energy total osc cost spare⟩

end SquarePacking.Deficiency.ColumnPitch
