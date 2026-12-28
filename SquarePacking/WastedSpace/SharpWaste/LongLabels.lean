module

public import SquarePacking.WastedSpace.SharpWaste.EntryShift
public import SquarePacking.WastedSpace.SharpWaste.Eligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform exclusions for long windows

A single exceptional set of labels suffices for every placement
of the entering grid. The width estimate holds at all heights,
including sections outside the region where the phase is tested.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem phase_box {ι : Type} (tile : ι → UnitSquare) (d : TransportDirection)
    (a t R : ℝ) (c : ℂ) :
    (∫ p in box (d.physical (a, t)) R, ‖character tile d p - c‖) =
      ∫ p in box (a, t) R, ‖phaseSection tile d p.2 p.1 - c‖ := by
  cases d with
  | vertical => rfl
  | horizontal =>
    unfold box
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
    exact integral_prod_swap (fun p : Point => ‖phaseSection tile .horizontal p.2 p.1 - c‖)

variable {ι : Type} {tile : ι → UnitSquare} {d : TransportDirection} {δ s r : ℝ}
  {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

theorem EntryBudget.windows (budget : EntryBudget tile δ d F r D)
    (hv : ContDiff ℝ 1 v) {T β E : ℝ} (pt : 0 < T) (pb : 0 < β) (sr : s ≤ r)
    (cost : (∫ y, D y) ≤ E) :
    ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (2 * T * E / β) ∧
    ∀ x ∉ V, ∀ a b, x ∈ Icc a b → b - a ≤ T →
      Restart.swept F (windowDensity tile ∘ d.physical) a b s r ≤ β ∧
      ∀ t ∈ Icc s r, |F.position t b - F.position t a - (b - a)| ≤ β := by
  obtain ⟨m, i, val⟩ := neighborhood_cost budget.measurable budget.integrable pt
  refine ⟨{x | β ≤ neighborhoodCost D T x}, measurableSet_le measurable_const m, ?_, ?_⟩
  · refine (tail_volume i (fun x => integral_nonneg budget.nonneg) pb).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [val]
    gcongr
  intro x hx a b h w
  have small : (∫ y in Icc a b, D y) ≤ β := by
    apply le_trans _ (le_of_not_ge hx)
    exact setIntegral_mono_set budget.integrable.integrableOn (ae_of_all _ budget.nonneg)
      (Filter.Eventually.of_forall (Icc_subset_Icc (by linarith [h.2]) (by linarith [h.1])))
  have cw : Continuous (windowDensity tile ∘ d.physical) :=
    (continuous_hole_charge _ 200).comp d.physical.continuous
  obtain ⟨ii, eq⟩ := label_mass F hv cw a b sr
  exact ⟨eq.symm.trans_le ((integral_mono ii budget.integrable.integrableOn
    budget.density).trans small), fun _ ht => (budget.width hv (h.1.trans h.2) ht).trans small⟩

theorem EntryBudget.interior (budget : EntryBudget tile δ d F r D)
    {L S E : ℝ} (ps : 0 ≤ S) (pe : 0 ≤ E)
    (shift : ∀ t ∈ Icc s r, ∀ x, |F.position t x - x| ≤ E)
    (hv : ContDiff ℝ 1 v) (cost : (∫ y, D y) ≤ E)
    {V : Set ℝ} (mv : MeasurableSet V) {W : ℝ} (pw : 0 ≤ W)
    (size : volume V ≤ ENNReal.ofReal W) :
    ∀ t ∈ Icc s r, ∃ Y : Set ℝ, volume Y ≤ ENNReal.ofReal (W + 2 * S + 3 * E) ∧
      ∀ y ∈ Icc 0 L, y ∉ Y → ∃ x ∉ V, F.position t x = y ∧ Icc (x - S) (x + S) ⊆ Icc 0 L := by
  intro t ht
  refine ⟨F.position t '' V ∪ (Icc 0 (S + E) ∪ Icc (L - (S + E)) L), ?_, ?_⟩
  · apply (measure_union_le ..).trans
    apply (add_le_add ((budget.image hv mv ht).trans (add_le_add size
      (ENNReal.ofReal_le_ofReal cost))) (measure_union_le ..)).trans_eq
    rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel,
      ← ENNReal.ofReal_add pw pe, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  intro y hy out
  obtain ⟨x, rfl⟩ := (F.bijective t).surjective y
  have low : S + E < F.position t x :=
    lt_of_not_ge fun h => out (Or.inr (Or.inl ⟨hy.1, h⟩))
  have high : F.position t x < L - (S + E) :=
    lt_of_not_ge fun h => out (Or.inr (Or.inr ⟨h, hy.2⟩))
  obtain ⟨l, u⟩ := abs_le.mp (shift t ht x)
  exact ⟨x, fun h => out (Or.inl ⟨x, h, rfl⟩), rfl, Icc_subset_Icc (by linarith) (by linarith)⟩

end SquarePacking.WastedSpace.SharpWaste
