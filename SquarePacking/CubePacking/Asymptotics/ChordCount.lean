module

public import SquarePacking.CubePacking.Asymptotics.ChordPrism
public import SquarePacking.CubePacking.Asymptotics.FaceFlux
import Mathlib.MeasureTheory.Integral.Prod

/-! # Counting complete unit chords in a strictly compressed packing -/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking

private theorem chord_count_on_line {n k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hsk : s < k)
    {B : Fin n → Set ℝ} (hm : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hc : ∀ i, B i ⊆ Icc 0 s) (hb : ∀ i, volume (B i) = 0 ∨ volume (B i) = 1) :
    volume (⋃ i, B i) ≤ (↑(k - 1) : ℝ≥0∞) := by
  classical
  let indices := Finset.univ.filter fun i => volume (B i) = 1
  have he : volume (⋃ i, B i) = (indices.card : ℝ≥0∞) := by
    rw [measure_iUnion hd hm, tsum_fintype]
    calc
      _ = ∑ i, if volume (B i) = 1 then (1 : ℝ≥0∞) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hb i with h | h <;> simp [h]
      _ = _ := by simp [indices]
  have h := measure_mono (μ := volume) (iUnion_subset hc)
  rw [he, Real.volume_Icc, sub_zero] at h
  have hn : (indices.card : ℝ) ≤ s := by
    simpa only [ENNReal.toReal_natCast, ENNReal.toReal_ofReal hs] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hnk : indices.card < k := by exact_mod_cast hn.trans_lt hsk
  rw [he]
  exact_mod_cast (show indices.card ≤ k - 1 by omega)

namespace Packing

/-- A strict packing loses at least one chord per vertical line in the integer box.
The error is bounded by the sum of the transverse widths of the almost vertical normals. -/
theorem chord_count {n k : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s) (hs : 0 ≤ s) (hsk : s < k) :
    (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 - n +
      5 * ∑ i, (P.tile i).residualWidth 0 ((P.tile i).dominantNormal 0) := by
  classical
  let J (i : Fin n) := (P.tile i).dominantNormal 0
  let B (i : Fin n) := (P.tile i).chordPrism (J i)
  have hm (i) : MeasurableSet (B i) := (P.tile i).measurableSet_chordPrism _
  have ho (i) : B i ⊆ (P.tile i).openTile :=
    (P.tile i).chordPrism_subset_openTile ((P.tile i).dominantNormal_ne_zero 0)
  have hc (i) : B i ⊆ container 3 s :=
    (ho i).trans ((P.tile i).openTile_subset_closedTile.trans (P.contained i))
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun i j hij => (P.disjoint hij).mono (ho i) (ho j)
  have hf (i) : volume (B i) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (P.tile i).openTile ≠ ⊤) (measure_mono (ho i))
  let f (v : ℝ × Point 2) : Point 3 := Fin.cons v.1 v.2
  have hpres : MeasurePreserving f := measurePreserving_verticalCoordinates
  have section_meas (w : Point 2) : Measurable (fun t : ℝ => f (t,w)) :=
    hpres.measurable.comp (measurable_id.prodMk measurable_const)
  have bound : volume (⋃ i, B i) ≤ (↑(k - 1) : ℝ≥0∞) * (k : ℝ≥0∞) ^ 2 := by
    rw [← hpres.measure_preimage (MeasurableSet.iUnion hm).nullMeasurableSet,
      Measure.volume_eq_prod,
      Measure.prod_apply_symm ((MeasurableSet.iUnion hm).preimage hpres.measurable)]
    calc
      _ ≤ ∫⁻ w : Point 2, (container 2 k).indicator (fun _ => (↑(k - 1) : ℝ≥0∞)) w := by
        apply lintegral_mono
        intro w
        let S (i : Fin n) := (fun t : ℝ => f (t,w)) ⁻¹' B i
        change volume ((fun t : ℝ => f (t,w)) ⁻¹' ⋃ i, B i) ≤ _
        rw [preimage_iUnion]
        by_cases hw : w ∈ container 2 k
        · rw [indicator_of_mem hw]
          apply chord_count_on_line hs hsk (fun i => (hm i).preimage (section_meas w))
            (fun i j h => (hd h).preimage _)
          · intro i t ht
            exact ⟨(hc i ht).1 0, (hc i ht).2 0⟩
          · exact fun i => (P.tile i).chordPrism_fiber ((P.tile i).dominantNormal_ne_zero 0) w
        · rw [indicator_of_notMem hw]
          suffices (⋃ i, S i) = ∅ by change volume (⋃ i, S i) ≤ 0; simp [this]
          apply eq_empty_iff_forall_notMem.mpr
          intro t ht
          obtain ⟨i, hi⟩ := mem_iUnion.mp ht
          exact hw ⟨fun j => (hc i hi).1 j.succ, fun j => ((hc i hi).2 j.succ).trans hsk.le⟩
      _ = _ := by
        rw [lintegral_indicator_const (show MeasurableSet (container 2 k) from measurableSet_Icc),
          volume_container]
        simp
  have hk : 0 < k := by exact_mod_cast hs.trans_lt hsk
  have hr := ENNReal.toReal_mono (by finiteness) bound
  change volume.real (⋃ i, B i) ≤ _ at hr
  rw [measureReal_iUnion_fintype hd hm hf, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub hk, Nat.cast_one] at hr
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (P.tile i).chordPrism_volume_lower ((P.tile i).dominantNormal_ne_zero 0))
  change ∑ i : Fin n, (1 - 5 * (P.tile i).residualWidth 0 (J i)) ≤ ∑ i, volume.real (B i) at hsum
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  change (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 - n + 5 * ∑ i, (P.tile i).residualWidth 0 (J i)
  linarith

/-- The strict packing count in terms of the angular first moment of its tiles. -/
theorem chord_count_angularFlux {n k : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s)
    (hs : 0 ≤ s) (hsk : s < k) :
    (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 - n + 30 * ∑ i, (P.tile i).faceFlux (UnitCube.angularWeight 0) 0 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (P.tile i).residualWidth_le_angularFlux 0
  rw [← Finset.mul_sum] at h
  linarith [P.chord_count hs hsk]

end Packing
end SquarePacking.HypercubePacking
