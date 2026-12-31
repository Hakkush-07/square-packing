module

public import SquarePacking.SquareCovering.Sharp.Projection
public import SquarePacking.WastedSpace.SharpWaste.LabelWidth

/-! # Area of a tilted set from a directional exception and the opposite projection -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

open Rigidity.Current

def ownerTilt (t : Fin n → UnitSquare) (L : ℝ) := raw t L UnitSquare.inclination

theorem owner_nonneg (t : Fin n → UnitSquare) (L : ℝ) (p : Point) :
    0 ≤ ownerTilt t L p := UnitSquare.inclination_nonneg _

theorem owner_measurable (t : Fin n → UnitSquare) (L : ℝ) : Measurable (ownerTilt t L) :=
  raw_measurable ..

theorem owner_off {p : Point} (out : p ∉ rect L L) : ownerTilt t L p = 0 := by
  simp [ownerTilt, raw, representative, ownerAngle_off out, UnitSquare.inclination]

theorem owner_hit (c : Covers t (rect L L)) (hl : 0 ≤ L) (p : Point) :
    ∃ i, p ∈ (complete t L i).closedTile ∧ (complete t L i).inclination = ownerTilt t L p := by
  obtain ⟨i, hi, eq⟩ := c.label hl p
  exact ⟨i, hi, by simp [UnitSquare.inclination, ownerTilt, raw, representative, eq]⟩

theorem owner_envelope (c : Covers t (rect L L)) (hl : 0 ≤ L) (p : Point) :
    ownerTilt t L p ≤ envelope t p := by
  obtain ⟨i, hi, eq⟩ := owner_hit c hl p
  rw [← eq]
  exact envelope_dominates hi (by simp)

theorem rect_in_sections (d : TransportDirection) (L : ℝ) (p : Point) :
    d.physical p ∈ rect L L ↔ p ∈ rect L L := by
  cases d <;> simp [TransportDirection.physical, rect, and_comm]

theorem projected_area {f : Point → ℝ} (mf : Measurable f)
    {X : ℝ → ℝ} (ix : Integrable X) (nx : ∀ x, 0 ≤ X x)
    (dom : ∀ p, f (d.physical p) ≤ X p.2)
    {U : Set Point} (mu : MeasurableSet U) {A u : ℝ}
    (sz : ∀ y ∈ Icc 0 L, volume {x | (x, y) ∈ U} ≤ ENNReal.ofReal A)
    (hu : 0 < u) :
    volume {p | p ∈ rect L L ∧ u ≤ f p ∧ d.physical.symm p ∈ U} ≤
      ENNReal.ofReal ((∫ y, X y) / u) * ENNReal.ofReal A := by
  let Z := {p | p ∈ rect L L ∧ u ≤ f p ∧ d.physical.symm p ∈ U}
  have mz : MeasurableSet Z := (measurableSet_Icc.prod measurableSet_Icc).inter
    ((measurableSet_le measurable_const mf).inter
      (mu.preimage d.physical.symm.continuous.measurable))
  let V := d.physical ⁻¹' Z
  have mv : MeasurableSet V := mz.preimage d.physical.continuous.measurable
  have mx : MeasurableSet (toMeasurable volume {y | u ≤ X y}) := measurableSet_toMeasurable _ _
  change volume Z ≤ _
  rw [← (physical_preserves d).measure_preimage mz.nullMeasurableSet]
  change volume V ≤ _
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm mv]
  apply le_trans (b := ∫⁻ y, (toMeasurable volume {y | u ≤ X y}).indicator
    (fun _ => ENNReal.ofReal A) y)
  · apply lintegral_mono
    intro y
    by_cases empty : (fun x => (x, y)) ⁻¹' V = ∅
    · simp [empty]
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr empty
    change d.physical (x, y) ∈ Z at hx
    rw [indicator_of_mem (subset_toMeasurable volume _ (show u ≤ X y from
      hx.2.1.trans (dom (x, y))))]
    apply le_trans _ (sz y ((rect_in_sections d L _).mp hx.1).2)
    apply measure_mono
    intro a ha
    change d.physical (a, y) ∈ Z at ha
    simpa using ha.2.2
  rw [lintegral_indicator mx, setLIntegral_const, measure_toMeasurable, mul_comm]
  exact mul_le_mul_left (tail_volume ix nx hu) _

end SquarePacking.SquareCovering.Sharp
