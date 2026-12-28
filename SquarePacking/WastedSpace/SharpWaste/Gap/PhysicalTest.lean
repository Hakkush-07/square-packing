module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TurnRectangle
import Mathlib.Tactic.Linarith

/-! # A common exception for missing high tiles and horizontal phase changes -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

variable {n : ℕ} {L γ a b l u M e α δ ε : ℝ}
    {P : Packing (Fin n) L L} {H : Finset (Fin n)} {D E : Set Point}

/-- Exterior tiles are harmless for the flatness test. The exceptional
area for the corner argument itself is computed on the finite board. -/
def phaseException (P : Packing (Fin n) L L) (H : Finset (Fin n)) (γ a b l u ε : ℝ) :=
  let Q := region γ a b l u
  unturn γ ⁻¹' (offHigh P.tile H Q ∪ failedShift P.pinwheelCompletion Q (frameStep γ) ε)

theorem phaseException_measurable (hl : 0 ≤ L) (P : Packing (Fin n) L L)
    (H : Finset (Fin n)) (γ a b l u ε : ℝ) :
    MeasurableSet (phaseException P H γ a b l u ε) :=
  ((offHigh_measurable _ _ (region_measurable ..)).union
    (measurable_failedShift (P.pinwheelCompletion_disjoint hl hl)
      (region_measurable ..) _ _)).preimage (unturn_measurable γ)

theorem phase_occupied {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc l u)
    (good : (x, y) ∉ phaseException P H γ a b l u ε) :
    ∃ i ∈ H, (x, y) ∈ (turned γ P.tile i).openTile := by
  have hz : unturn γ (x, y) ∈ region γ a b l u := by
    rw [region,mem_preimage,coord_unturn]
    exact ⟨hx,hy⟩
  by_contra miss
  apply good
  left
  exact ⟨hz,fun h => let ⟨i,hi,hit⟩ := mem_iUnion₂.mp h; miss ⟨i,hi,unturn_mem.mp hit⟩⟩

theorem phase_comparison (hl : 0 ≤ L) (high : ∀ i ∈ H, (P.tile i).signedAngle = γ) :
    HorizontalTest (turned γ P.tile) a b l u (cos γ) (sin γ) (halfHeight γ) ε
      (phaseException P H γ a b l u ε) := by
  intro x hx j hj k hk len ok ok' i m hi hm
  have dis := framed_disjoint P.disjoint .vertical (highFrame γ)
  have same {y : ℝ} (hy : y ∈ Icc l u) (out : (x, y) ∉ phaseException P H γ a b l u ε)
      {r : Fin n} (hit : (x, y) ∈ (turned γ P.tile r).openTile) : r ∈ H := by
    obtain ⟨s,hs,mem⟩ := phase_occupied hx hy out
    have eq : r = s := by_contra fun ne => disjoint_left.mp (dis ne) hit mem
    exact eq.symm ▸ hs
  rw [← physical_horizontal hl (high i (same hj ok hi)) hi,
    ← physical_horizontal hl (high m (same hk ok' hm)) hm,unturn_shift len]
  apply le_of_not_gt
  intro bad
  apply ok
  right
  refine ⟨?_,bad⟩
  rw [region,mem_preimage,coord_unturn]
  exact ⟨hx,hj⟩

theorem phase_exception_size (hl : 0 ≤ L) (P : Packing (Fin n) L L) (H : Finset (Fin n))
    (md : MeasurableSet D) (fd : volume D ≠ ∞) (me : MeasurableSet E) (fe : volume E ≠ ∞)
    (pm : 0 < M) (pe : 0 < e) (tol : 0 < ε) (nd : 0 ≤ δ) (small : α ≤ 2 * ε * δ)
    (shift : halfHeight γ ≤ M / e)
    (cover : ∀ p ∈ region γ a b l u, box p (M / e) ⊆ D)
    (flat : ∀ z ∈ D, z ∉ E → horizontalFlat P.pinwheelCompletion M e α z) :
    volume (phaseException P H γ a b l u ε) ≤ ENNReal.ofReal
      (volume.real (offHigh P.tile H (region γ a b l u)) +
        (δ * volume.real D + volume.real E)) := by
  have err := horizontal_shift (P.pinwheelCompletion_disjoint hl hl)
    (region_measurable ..) (region_finite γ a b l u) md fd me fe pm pe tol nd small
    (frameStep_small shift) cover flat
  have fin := region_finite γ a b l u
  let Q := region γ a b l u
  have small₁ : volume (offHigh P.tile H Q) ≠ ∞ := measure_ne_top_of_subset sdiff_subset fin
  have small₂ : volume (failedShift P.pinwheelCompletion Q (frameStep γ) ε) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left fin
  dsimp only [phaseException]
  rw [unturn_volume,ENNReal.ofReal_add measureReal_nonneg
    (add_nonneg (mul_nonneg nd measureReal_nonneg) measureReal_nonneg),
    measureReal_def,ENNReal.ofReal_toReal small₁]
  apply (measure_union_le ..).trans
  exact add_le_add le_rfl ((ENNReal.ofReal_toReal small₂).symm.le.trans
    (ENNReal.ofReal_le_ofReal err))

end SquarePacking.WastedSpace.SharpWaste.Gap
