module

public import SquarePacking.WastedSpace.Transition.Clearance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A measurable reserve in the completed packing -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

variable {k n : ℕ} {r d t μ R : ℝ} {a b : ℝ → ℝ}

/-- Use the holes of the completion, so that the angular argument can
consume this set without paying for any boundary discrepancy. -/
def reserve (P : Packing (Fin n) (k + r) (k + r)) (t μ R : ℝ) (a b : ℝ → ℝ) :=
  (slitHoles P t a b ∩ clearCells P μ R) ∩ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ

theorem reserve_measurable (P : Packing (Fin n) (k + r) (k + r)) (t μ R : ℝ)
    (ha : Mask d a) (hb : Mask d b) (hd : 0 ≤ d) :
    MeasurableSet (reserve P t μ R a b) :=
  ((measurable_slitHoles P t ha hb hd).inter (measurable_clearCells P μ R)).inter
    (MeasurableSet.iUnion fun i => (P.pinwheelCompletion i).isClosed_closedTile.measurableSet).compl

theorem reserve_clear {P : Packing (Fin n) (k + r) (k + r)} {z : Point}
    (hz : z ∈ reserve P t μ R a b) :
    z ∈ P.uncovered ∩ AboveInt.slitSet r ∧ clear P μ R z :=
  ⟨⟨hz.1.1.1, active_subset _ _ _ hz.1.1.2.1⟩, clear_of_mem hz.1.2⟩

/-- The unreserved waste dominates all waste outside the two periodic
families, including when the masks vanish on some lines. -/
theorem outside (P : Packing (Fin n) (k + r) (k + r)) (t μ R : ℝ)
    (ha : Mask d a) (hb : Mask d b) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    AboveInt.nonSlitWaste P r ≤ P.waste - volume.real (reserve P t μ R a b) := by
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  have fin := (P.volume_uncovered hl).trans_ne ENNReal.ofReal_ne_top
  have sub : reserve P t μ R a b ⊆ P.uncovered := fun _ hz => hz.1.1.1
  have cost := measureReal_sdiff sub (reserve_measurable P t μ R ha hb hd) fin
  have eq : volume.real P.uncovered = P.waste := by
    rw [measureReal_def, P.volume_uncovered hl, ENNReal.toReal_ofReal (P.waste_nonneg hl hl)]
  rw [eq] at cost
  rw [← cost]
  apply measureReal_mono _ (ne_top_of_le_ne_top fin (measure_mono sdiff_subset))
  exact fun _ hz => ⟨hz.1, fun h => hz.2 (reserve_clear h).1.2⟩

private theorem same_area (P : Packing (Fin n) (k + r) (k + r)) (hr : 0 ≤ r)
    (S : Set Point) (sub : S ⊆ P.uncovered) :
    volume.real (S ∩ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ) = volume.real S := by
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  have inside : (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ ⊆ P.uncovered := by
    intro z hz
    constructor
    · by_contra out
      obtain ⟨i,h⟩ := ExteriorQuadrant.exists_cell_outside hl out
      exact hz (mem_iUnion.mpr ⟨Sum.inr i,h⟩)
    intro mem
    obtain ⟨i,h⟩ := mem_iUnion.mp mem
    exact hz (mem_iUnion.mpr ⟨Sum.inl i,h⟩)
  have eq := ae_eq_of_subset_of_measure_ge inside
    (P.volume_uncovered hl |>.trans (P.volume_pinwheelCompletion_uncovered hl).symm).le
    (MeasurableSet.iUnion fun i => (P.pinwheelCompletion i).isClosed_closedTile.measurableSet
      ).compl.nullMeasurableSet ((P.volume_uncovered hl).trans_ne ENNReal.ofReal_ne_top)
  rw [measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [eq] with z hz
  exact ⟨fun h => h.1, fun h => ⟨h,hz.mpr (sub h)⟩⟩

def error (P : Packing (Fin n) (k + r) (k + r)) (D C d t μ R : ℝ) (a b : ℝ → ℝ) :=
  slitError P D d t a b + C * r * (R + 6) ^ 2 * P.waste / μ

/-- Joint slit charge with clearance, before passage to a limit. -/
theorem reserve_bound :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧
    ∀ {k n : ℕ} {r d t μ R : ℝ} {a b : ℝ → ℝ}, 0 ≤ r → r ≤ 1 / 2 →
      0 ≤ d → 0 < t → 2 * t ≤ μ → 0 ≤ R → Mask d a → Mask d b →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      r * ((∫ u in Icc 0 (k + r), a u) + ∫ u in Icc 0 (k + r), b u) ≤
        volume.real (reserve P t μ R a b) + error P D C d t μ R a b := by
  obtain ⟨D,pd,charge⟩ := slit_charge
  obtain ⟨C,pc,loss⟩ := clearance_loss
  refine ⟨D,C,pd,pc,?_⟩
  intro k n r d t μ R a b hr hu hd ht sep pos ha hb P
  have h := charge hr hu hd ht ha hb P
  have m := measurable_clearCells P μ R
  have l := loss hr hu sep (by linarith) pos P _
    ((measurable_slitHoles P t ha hb hd).diff m)
    (fun _ hz => active_subset _ _ _ hz.1.2.1) (fun _ hz => hz.1.2.2) (fun _ hz => hz.2)
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  have fin : volume (slitHoles P t a b) ≠ ⊤ := ne_top_of_le_ne_top
    ((P.volume_uncovered hl).trans_ne ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
  have split := measureReal_inter_add_sdiff m fin
  unfold reserve error
  rw [same_area P hr (slitHoles P t a b ∩ clearCells P μ R) (fun _ hz => hz.1.1)]
  linarith only [h, l, split]

end SquarePacking.WastedSpace.Transition
