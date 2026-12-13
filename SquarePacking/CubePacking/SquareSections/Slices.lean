module

public import SquarePacking.CubePacking.Sections.SquareCount
public import SquarePacking.CubePacking.Sections.HorizontalSlices
import Mathlib.Tactic.FinCases

/-! # Simultaneous ordinary slices of a packing with touching tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace SquarePacking.CubePacking.SquareSections

/-- At an ordinary height the boundary of each cube has zero planar area. -/
def Regular {ι : Type*} {L : ℝ} (P : Packing ι L) (z : ℝ) : Prop :=
  ∀ i, (P.tile i).sectionAt z =ᵐ[volume] (atHeight z ⁻¹' (P.tile i).openTile)

private theorem ae_regular {ι : Type*} [Countable ι] {L : ℝ} (P : Packing ι L) :
    ∀ᵐ z ∂volume, Regular P z := by
  apply ae_all_iff.mpr
  intro i
  let q := P.tile i
  let B := q.closedTile \ q.openTile
  have hm : MeasurableSet B :=
    q.isClosed_closedTile.measurableSet.diff q.isOpen_openTile.measurableSet
  have hv : volume B = 0 := by
    dsimp [B]
    rw [measure_sdiff q.openTile_subset_closedTile q.isOpen_openTile.measurableSet.nullMeasurableSet
      (by simp)]
    simp
  have hc : Continuous (fun x : ℝ × SquarePacking.Point => atHeight x.1 x.2) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_snd.fst
    · exact continuous_snd.snd
    · exact continuous_fst
  have hmeas : Measurable (fun z : ℝ => volume (atHeight z ⁻¹' B)) :=
    measurable_measure_prodMk_left (hm.preimage hc.measurable)
  rw [volume_eq_lintegral_slice hm, lintegral_eq_zero_iff hmeas] at hv
  filter_upwards [hv] with z hz
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p hp
  exact ⟨fun h => by_contra fun hn => hp ⟨h, hn⟩, fun h => q.openTile_subset_closedTile h⟩

/-- One offset works for every sampled plane, with the original horizontal footprint. -/
theorem exists_regular_offset {ι κ : Type*} [Countable ι] [Countable κ] {L : ℝ}
    (P : Packing ι L) (hL : L < 5) (z : κ → ℝ) :
    ∃ u ∈ Ioo (L - 5) 0, ∀ j, Regular P (u + z j) := by
  have hall : ∀ᵐ u ∂volume, ∀ j, Regular P (u + z j) := ae_all_iff.mpr fun j =>
    (measurePreserving_add_right volume (z j)).quasiMeasurePreserving.ae (ae_regular P)
  exact Measure.exists_mem_of_measure_ne_zero_of_ae
    ((isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr (by linarith))).ne')
    (ae_restrict_of_ae hall)

variable {ι : Type*} [Fintype ι] {L z : ℝ} {P : Packing ι L}

theorem Regular.sum_area_le (regular : Regular P z) (hL : 0 ≤ L) :
    ∑ i, volume.real ((P.tile i).sectionAt z) ≤ L ^ 2 := by
  let S := fun i => atHeight z ⁻¹' (P.tile i).openTile
  have rectVol := SquarePacking.Packing.volume_rect (b := L) hL
  have h := sum_volumeReal_le (S := S) (T := rect L L)
    (by rw [rectVol]; exact ENNReal.ofReal_ne_top)
    (fun i => (P.tile i).isOpen_openTile.measurableSet.preimage (continuous_atHeight z).measurable)
    (fun _ _ hij => (P.disjoint hij).preimage (atHeight z))
    (fun i => (preimage_mono (P.tile i).openTile_subset_closedTile).trans (P.sectionAt_subset i z))
  simpa [S, measureReal_def, ← measure_congr (regular _), rectVol,
    ENNReal.toReal_ofReal (mul_nonneg hL hL), pow_two] using h

/-- Choose a square from each qualifying closed section. Open overlaps would have positive area. -/
def Regular.inscribedPacking (regular : Regular P z) :
    SquarePacking.Packing {i // i ∈ P.squareTiles z} L L := by
  classical
  have contains (i : {i // i ∈ P.squareTiles z}) : (P.tile i.val).containsSquareAt z :=
    (Finset.mem_filter.mp i.prop).2
  choose t ht using contains
  refine ⟨t, fun i => (ht i).trans (P.sectionAt_subset i.val z), ?_⟩
  intro i j hij
  have hd :=
    ((P.disjoint (Subtype.val_injective.ne hij)).preimage (atHeight z)).aedisjoint (μ := volume)
  have hzero : AEDisjoint volume (t i).openTile (t j).openTile :=
    (hd.congr (regular i.val) (regular j.val)).mono
      ((t i).openTile_subset_closedTile.trans (ht i))
      ((t j).openTile_subset_closedTile.trans (ht j))
  exact disjoint_left.mpr fun p hi hj =>
    ((t i).isOpen_openTile.inter (t j).isOpen_openTile).measure_pos volume ⟨p, hi, hj⟩ |>.ne' hzero

theorem Regular.card_le_planar (regular : Regular P z) (hL : 0 ≤ L) :
    (P.squareTiles z).card ≤ SquarePacking.packingNumber L L := by
  simpa using regular.inscribedPacking.card_le_packingNumber hL hL

end SquarePacking.CubePacking.SquareSections
