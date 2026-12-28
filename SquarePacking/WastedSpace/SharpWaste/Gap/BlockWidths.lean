module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OriginFlux
public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafWidths
import Mathlib.Tactic.Linarith

/-! # Comparison of physical widths on the first and later leaves -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {n N : ℕ} {X : Finset ℕ} {c : ℕ → ℝ}

theorem block_widths (pair : TransversePair F G)
    (C : NodeChain (stepNodes n N X)) (ord : Monotone c ∨ Antitone c)
    (pn : 0 < N) (U : ℕ → Set ℝ) (mu : ∀ i, MeasurableSet (U i))
    {A : ℝ} (slow : ∀ z, |w z| ≤ A) :
    let I := C.steps (stepStarts n N X)
    let width := ∑ i ∈ I, sectionWidth F G (c (C.origin i)) (U i)
    let mass := ∑ i ∈ I, ∫⁻ l in U i, leafJac F G (c (C.node i)) l
    let fee := N * ∫⁻ t, lineFlux v t
    width ≤ mass + fee ∧ mass ≤ ENNReal.ofReal (1 + A ^ 2) * width + fee := by
  intro I width mass fee
  have shift := origin_transport pair C ord pn U
  refine ⟨(Finset.sum_le_sum fun i _ =>
    (pair.width_bounds (c (C.origin i)) (mu i) slow).1).trans shift.1,
    shift.2.trans (add_le_add ?_ le_rfl)⟩
  unfold width
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (pair.width_bounds (c (C.origin i)) (mu i) slow).2

/-- The area of a test at the start of a step can be replaced by its
area on the first leaf. The same estimate applies to any chosen subset
of steps by taking the remaining tests empty. -/
theorem block_areas (pair : TransversePair F G)
    (C : NodeChain (stepNodes n N X)) (ord : Monotone c ∨ Antitone c)
    (pn : 0 < N) (U : ℕ → Set ℝ) (mu : ∀ i, MeasurableSet (U i))
    {A : ℝ} (slow : ∀ z, |w z| ≤ A) :
    let I := C.steps (stepStarts n N X)
    let W := fun (a : ℕ → ℕ) => ∑ i ∈ I, sectionWidth F G (c (a i)) (U i)
    let fee := N * ∫⁻ t, lineFlux v t
    W C.origin ≤ ENNReal.ofReal (1 + A ^ 2) * W C.node + fee ∧
      W C.node ≤ ENNReal.ofReal (1 + A ^ 2) * W C.origin + fee := by
  intro I W fee
  have shift := block_widths pair C ord pn U mu slow
  refine ⟨shift.1.trans (add_le_add ?_ le_rfl),
    (Finset.sum_le_sum fun i _ => (pair.width_bounds (c (C.node i)) (mu i) slow).1).trans shift.2⟩
  unfold W
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (pair.width_bounds (c (C.node i)) (mu i) slow).2

end SquarePacking.WastedSpace.SharpWaste.Gap
