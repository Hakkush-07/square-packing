module

public import SquarePacking.Deficiency.ChordCounting
import Mathlib.Tactic.Linarith

/-! # Missing length on actual rows

Use open tile sections so that the chords are disjoint even on a
horizontal edge. Boundary points have no effect on the area identity.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

variable {k n : ℕ} (P : Packing (Fin n) k k)

def holes (y : ℝ) : Set ℝ := Icc 0 k \ ⋃ i, (P.tile i).chordSection y

def holeArea (T : Set ℝ) := volume.real (P.uncovered ∩ Prod.snd ⁻¹' T)

theorem holeArea_mono {T U : Set ℝ} (h : T ⊆ U) : holeArea P T ≤ holeArea P U :=
  measureReal_mono (inter_subset_inter_right _ (preimage_mono h))
    (ne_top_of_le_ne_top (P.volume_uncovered (Nat.cast_nonneg _) ▸ ENNReal.ofReal_ne_top :
      volume P.uncovered ≠ ∞) (measure_mono inter_subset_left))

theorem measurable_holes (y : ℝ) : MeasurableSet (holes P y) :=
  measurableSet_Icc.diff (MeasurableSet.iUnion fun i => (P.tile i).measurableSet_chordSection y)

theorem holes_finite (y : ℝ) : volume (holes P y) ≠ ∞ :=
  ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sdiff_subset)

theorem holes_length (y : ℝ) :
    volume.real (holes P y) = k - ∑ i, (P.tile i).chordLength y := by
  have sub : (⋃ i, (P.tile i).chordSection y) ⊆ Icc 0 k :=
    iUnion_subset fun i _ hx => ((P.openTile_subset i hx).1).imp le_of_lt le_of_lt
  rw [holes, measureReal_sdiff sub
      (MeasurableSet.iUnion fun i => (P.tile i).measurableSet_chordSection y) measure_Icc_lt_top.ne,
    measureReal_iUnion_fintype (f := fun i => (P.tile i).chordSection y)
      (fun i j hij => (P.disjoint hij).preimage _)
      (fun i => (P.tile i).measurableSet_chordSection y)
      (fun i => (P.tile i).volume_chordSection_ne_top y),
    Real.volume_real_Icc, sub_zero, max_eq_left (Nat.cast_nonneg _)]
  rfl

theorem measurable_length : Measurable fun y => volume.real (holes P y) := by
  simp_rw [holes_length]
  exact measurable_const.sub (Finset.measurable_fun_sum _ fun i _ =>
    (P.tile i).measurable_chordLength)

theorem holes_area {T : Set ℝ} (ht : MeasurableSet T) (sub : T ⊆ Icc 0 (k : ℝ)) :
    (∫ y in T, volume.real (holes P y)) = holeArea P T := by
  let S := (Icc (0 : ℝ) k ×ˢ T) \ ⋃ i, (P.tile i).openTile
  have ms : MeasurableSet S := (measurableSet_Icc.prod ht).diff
    (MeasurableSet.iUnion fun i => (P.tile i).isOpen_openTile.measurableSet)
  have eq : P.uncovered ∩ Prod.snd ⁻¹' T =ᵐ[volume] S := by
    have ae : ∀ᵐ p ∂volume, ∀ i, p ∈ (P.tile i).closedTile ↔ p ∈ (P.tile i).openTile :=
      ae_all_iff.mpr fun i => (P.tile i).closedTile_ae_eq_openTile
    filter_upwards [ae] with p hp
    simp only [S, Packing.uncovered, rect, mem_inter_iff, mem_preimage, mem_sdiff,
      mem_prod, mem_iUnion, hp]
    exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, fun h =>
      ⟨⟨⟨h.1.1, sub h.1.2⟩, h.2⟩, h.1.2⟩⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => measureReal_nonneg)
    (measurable_length P).aestronglyMeasurable, holeArea, measureReal_def, measure_congr eq,
    Measure.volume_eq_prod, Measure.prod_apply_symm ms, ← lintegral_indicator ht]
  congr 1
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy, measureReal_def, ENNReal.ofReal_toReal (holes_finite P y)]
    congr 1
    ext x
    simp [holes, UnitSquare.chordSection, S, hy]
  rw [indicator_of_notMem hy]
  have he : (fun x => (x, y)) ⁻¹' S = ∅ :=
    eq_empty_of_forall_notMem fun _ h => hy h.1.2
  rw [he, measure_empty]

/-- A selection that meets every positive chord pays just the actual holes. -/
theorem chord_deficit {T : Set ℝ} {S : Finset (Fin n)} (ht : MeasurableSet T)
    (sub : T ⊆ Icc 0 (k : ℝ))
    (hit : ∀ i y, y ∈ T → 0 < (P.tile i).chordLength y → i ∈ S) :
    k * volume.real T - (∑ i ∈ S, ∫ y in T, (P.tile i).chordLength y) = holeArea P T := by
  have ft : volume T ≠ ∞ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sub)
  have fi := fun (i : Fin n) (_ : i ∈ S) => (P.tile i).integrable_chordLength.integrableOn (s := T)
  rw [← holes_area P ht sub, ← integral_finsetSum _ fi, mul_comm,
    ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub (integrableOn_const ft) (integrable_finsetSum _ fi)]
  apply setIntegral_congr_fun ht
  intro y hy
  simp only [holes_length, sub_right_inj]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    le_antisymm (le_of_not_gt fun h => hi (hit i y hy h)) ((P.tile i).chordLength_nonneg _)

end SquarePacking.Deficiency.StripCover
