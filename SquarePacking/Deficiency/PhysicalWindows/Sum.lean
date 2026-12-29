module

public import SquarePacking.Deficiency.PhysicalWindows.Active
public import SquarePacking.WastedSpace.SharpWaste.Spans.ErrorSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the short charges for a fixed pair of offsets -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι α β : Type} [Fintype β] {tile : ι → UnitSquare} {δ : ℝ}
    {S : β → Tube tile δ} {U H b ξ V N M cap k C e p B Z : ℝ}

theorem sum_active {X A : ℝ≥0∞} (pc : 0 < C) (pn : 0 < N) (pm : 0 < M) (px : 0 < ξ)
    (pk : 0 < k) (pp : 0 < p) (pb : 0 < B)
    (hc : 0 ≤ cap) (bound : cap * U ≤ k * b)
    (g : ∀ i, Shape (S i) U H b ξ V N C e)
    (pen : ∀ i, distance (S i).M (penalty (S i) M) (S i).l (S i).r ≤
      ENNReal.ofReal (B / M * (S i).budget))
    (err : ∀ i ∈ kept S b M N cap,
      (S i).M * |reference (S i) (S i).r - reference (S i) (S i).l| ≤ p * (S i).budget)
    (base : X + (∑ i : ↥(kept S b M N cap), jump (S i) cap (frozen (S i)) (penalty (S i) M)) ≤
      A + ∑ i : ↥(kept S b M N cap),
        remainder (S i) Z ((S i).l + 2) ((S i).r - 3) 1 (frozen (S i)) (penalty (S i) M)) :
    X + (∑ i, charge (S i) M cap) ≤ A + (∑ i, edgeCost (S i) Z) +
      ENNReal.ofReal (fee p k N B M * ∑ i, (S i).budget) := by
  let D := fun i => distance (S i).M (penalty (S i) M) (S i).l (S i).r
  have finite : ∑ i, D i ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ =>
    ne_of_lt ((pen i).trans_lt ENNReal.ofReal_lt_top)
  apply cancel_cost finite _ (recovery pc pn pm px pk pp pb hc bound g pen err)
  let I := kept S b M N cap
  have sum (f : β → ℝ≥0∞) : (∑ i : ↥I, f i) = ∑ i ∈ I, f i := Finset.sum_attach I f
  rw [← sum (fun i => jump (S i) cap (frozen (S i)) (penalty (S i) M))]
  apply base.trans
  simp_rw [frozen_remainder]
  rw [Finset.sum_add_distrib, sum (fun i => edgeCost (S i) Z), sum D]
  exact add_le_add le_rfl (add_le_add (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))

def densityFactor := 2 * (diskArea 200).toReal

theorem density_nn : 0 ≤ densityFactor := by unfold densityFactor; positivity

variable {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}
    {T : β → Tube P.pinwheelCompletion δ}

theorem sum_costs (hl : 0 ≤ L) (par : Parallel T) (time : ∀ i, (T i).l ≤ (T i).r) :
    (∑ i, (T i).budget) ≤ densityFactor * P.waste := by
  classical
  let S := Finset.univ.filter (fun i => (T i).d = TransportDirection.vertical)
  have a := Spans.sum_budgets_of_le (S := S) hl par
    (d := .vertical) (fun _ hi => (Finset.mem_filter.mp hi).2) fun i _ => time i
  have b := Spans.sum_budgets_of_le (S := Finset.univ \ S) hl par
    (d := .horizontal) (fun i hi => by
      have ne : (T i).d ≠ .vertical := fun eq =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩)
      cases eq : (T i).d
      · exact (ne eq).elim
      · rfl) fun i _ => time i
  unfold densityFactor
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  linarith

end SquarePacking.Deficiency.PhysicalWindows
