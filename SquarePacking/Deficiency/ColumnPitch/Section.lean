module

public import SquarePacking.Deficiency.ColumnPitch.Chord
public import SquarePacking.Deficiency.StripCover.Block
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One line through each column

The central half has width 1/2. Choose a line whose gaps have total
length at most twice the uncovered area. Open tile sections count
edges as gaps and hence avoid exceptional choices at a boundary. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

variable {k n : ℕ} {X x l u : ℝ} {P : Packing (Fin n) k k}

def middle (X : ℝ) := Icc (X - 1 / 4) (X + 1 / 4)

def area (P : Packing (Fin n) k k) (X l u : ℝ) :=
  volume.real (P.uncovered ∩ (middle X ×ˢ Icc l u))

def missed (P : Packing (Fin n) k k) (x l u : ℝ) :=
  Icc l u \ ⋃ i, Prod.mk x ⁻¹' (P.tile i).openTile

theorem one_line (inside : middle X ×ˢ Icc l u ⊆ rect k k) :
    ∃ x ∈ middle X, volume.real (missed P x l u) ≤ 2 * area P X l u := by
  let R := middle X ×ˢ Icc l u
  let U := R \ ⋃ i, (P.tile i).openTile
  have mu : MeasurableSet U := (measurableSet_Icc.prod measurableSet_Icc).diff
    (MeasurableSet.iUnion fun i => (P.tile i).isOpen_openTile.measurableSet)
  have fu : volume U ≠ ∞ := measure_ne_top_of_subset sdiff_subset
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have eq : P.uncovered ∩ R =ᵐ[volume] U := by
    have ae : ∀ᵐ p ∂volume, ∀ i, p ∈ (P.tile i).closedTile ↔ p ∈ (P.tile i).openTile :=
      ae_all_iff.mpr fun i => (P.tile i).closedTile_ae_eq_openTile
    filter_upwards [ae] with p hp
    simp only [U, Packing.uncovered, mem_inter_iff, mem_sdiff, mem_iUnion, hp]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨inside h.1, h.2⟩, h.1⟩⟩
  let f := fun x => volume (Prod.mk x ⁻¹' U)
  have mf : Measurable f := measurable_measure_prodMk_left mu
  have mass : (∫⁻ x, f x) = volume U := by
    rw [Measure.volume_eq_prod, Measure.prod_apply mu]
  have fi : Integrable (fun x => (f x).toReal) :=
    integrable_toReal_of_lintegral_ne_top mf.aemeasurable (mass ▸ fu)
  have val : (∫ x, (f x).toReal) = area P X l u := by
    rw [area, measureReal_def, measure_congr eq, ← mass, integral_toReal mf.aemeasurable]
    exact ae_lt_top mf (mass ▸ fu)
  have wi : volume.real (middle X) = 1 / 2 := by
    rw [middle, Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  obtain ⟨x, hx, bound⟩ := exists_le_setAverage (s := middle X)
    ((measureReal_ne_zero_iff measure_Icc_lt_top.ne).mp (by
      change volume.real (middle X) ≠ 0
      rw [wi]; norm_num))
    measure_Icc_lt_top.ne fi.integrableOn
  have le := setIntegral_le_integral (s := middle X) fi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  rw [val] at le
  rw [setAverage_eq, smul_eq_mul, wi] at bound
  have section_eq : Prod.mk x ⁻¹' U = missed P x l u := by
    ext y
    simp [U, R, missed, hx]
  refine ⟨x, hx, ?_⟩
  rw [← section_eq]
  change (f x).toReal ≤ _
  linarith

end SquarePacking.Deficiency.ColumnPitch
