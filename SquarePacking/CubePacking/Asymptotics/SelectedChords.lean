module

public import SquarePacking.CubePacking.Asymptotics.CompleteChords
public import SquarePacking.HypercubePacking.FaceSections
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Counting complete chords on a selected set of vertical lines

Every complete chord in a strict packing has length at least one. Integrating
their number over a measurable transverse set gives the geometric counting
inequality used before the energy estimates in the deficiency proof. -/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking

/-- The middle half of each of the k unit intervals on a container edge. -/
def middleHalves (k : ℕ) : Set ℝ :=
  ⋃ i : Fin k, Icc ((i : ℝ) + 1 / 4) ((i : ℝ) + 3 / 4)

private theorem middleHalves_subset (k : ℕ) : middleHalves k ⊆ Icc 0 (k : ℝ) := by
  apply iUnion_subset
  intro i x hx
  have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  have hi₀ : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith only [hx.1, hx.2, hi, hi₀]

private theorem volume_middleHalves (k : ℕ) : volume.real (middleHalves k) = (k : ℝ) / 2 := by
  let I (i : Fin k) := Icc ((i : ℝ) + 1 / 4) ((i : ℝ) + 3 / 4)
  have hlt {i j : Fin k} (h : i < j) : Disjoint (I i) (I j) := by
    apply disjoint_left.mpr
    intro x hxi hxj
    have hij : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hxi.2, hxj.1, hij]
  have hd : Pairwise fun i j => Disjoint (I i) (I j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · exact (hlt h).symm
  change volume.real (⋃ i, I i) = _
  rw [measureReal_iUnion_fintype hd (fun _ => measurableSet_Icc)
    (fun _ => isCompact_Icc.measure_ne_top)]
  have hv (i) : volume.real (I i) = 1 / 2 := by
    rw [measureReal_def, Real.volume_Icc]
    norm_num
  simp_rw [hv]
  simp
  ring

private theorem middleHalves_good {k : ℕ} {G : Set ℝ} (hm : MeasurableSet G)
    (hc : G ⊆ Icc 0 (k : ℝ)) (hG : 3 * (k : ℝ) / 4 ≤ volume.real G) :
    (k : ℝ) / 4 ≤ volume.real (middleHalves k ∩ G) := by
  have hH := middleHalves_subset k
  have hfin : volume (Icc 0 (k : ℝ)) ≠ ⊤ := isCompact_Icc.measure_ne_top
  have h := measureReal_union_add_inter (s := middleHalves k) (μ := volume) hm
    (measure_ne_top_of_subset hH hfin) (measure_ne_top_of_subset hc hfin)
  have hU := measureReal_mono (μ := volume) (union_subset hH hc) hfin
  rw [volume_middleHalves] at h
  simp only [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (Nat.cast_nonneg k)]
    at hU
  change volume.real (middleHalves k ∪ G) ≤ (k : ℝ) at hU
  linarith only [h, hU, hG]

/-- Intersect the two good transverse sets with the middle halves. The resulting
measurable set of lines lies in the box and has area at least k²/16. -/
theorem middleHalves_selected_area {k : ℕ} (G : Fin 2 → Set ℝ)
    (hm : ∀ i, MeasurableSet (G i)) (hc : ∀ i, G i ⊆ Icc 0 (k : ℝ))
    (hG : ∀ i, 3 * (k : ℝ) / 4 ≤ volume.real (G i)) :
    let E := univ.pi (fun i => middleHalves k ∩ G i)
    MeasurableSet E ∧ E ⊆ container 2 k ∧ (k : ℝ) ^ 2 / 16 ≤ volume.real E := by
  have hH : MeasurableSet (middleHalves k) := MeasurableSet.iUnion fun _ => measurableSet_Icc
  refine ⟨MeasurableSet.univ_pi fun i => hH.inter (hm i), ?_, ?_⟩
  · intro p hp
    have h (i) := hc i (mem_univ_pi.mp hp i).2
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  · rw [measureReal_def, volume_pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
    calc
      _ = ((k : ℝ) / 4) * ((k : ℝ) / 4) := by ring
      _ ≤ _ := mul_le_mul (middleHalves_good (hm 0) (hc 0) (hG 0))
        (middleHalves_good (hm 1) (hc 1) (hG 1)) (by positivity) measureReal_nonneg

namespace Packing

private theorem line_chord_count {n k : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s)
    (hs : 0 ≤ s) (hsk : s < k) (w : Point 2) :
    ∑ i, ((P.tile i).completeChordFootprint ((P.tile i).dominantNormal 0)).indicator
      (fun _ => (1 : ℝ)) w ≤ (k : ℝ) - 1 := by
  classical
  let j (i : Fin n) := (P.tile i).dominantNormal 0
  let F (i : Fin n) := (P.tile i).completeChordFootprint (j i)
  let T (i : Fin n) := {t : ℝ | Fin.cons t w ∈ (P.tile i).completeChordRegion (j i)}
  have ho (i) := (P.tile i).completeChordRegion_subset_openTile (j i)
  have hm (i) : MeasurableSet (T i) :=
    ((P.tile i).measurableSet_completeChordRegion _).preimage
      (measurePreserving_verticalCoordinates.measurable.comp
        (measurable_id.prodMk measurable_const))
  have hd : Pairwise fun i l => Disjoint (T i) (T l) :=
    fun i l hil => ((P.disjoint hil).mono (ho i) (ho l)).preimage _
  have hc (i) : T i ⊆ Icc 0 s := by
    intro t ht
    have hp := P.contained i ((P.tile i).openTile_subset_closedTile (ho i ht))
    exact ⟨hp.1 0, hp.2 0⟩
  have hfin (i) : volume (T i) ≠ ⊤ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono (hc i))
  let hits := Finset.univ.filter fun i => w ∈ F i
  have count : (hits.card : ℝ) ≤ s := calc
    _ = ∑ i, (F i).indicator (fun _ => (1 : ℝ)) w := by simp [hits, Set.indicator]
    _ ≤ ∑ i, volume.real (T i) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hw : w ∈ F i
      · rw [indicator_of_mem hw, measureReal_def,
          (P.tile i).completeChord_fiber_volume ((P.tile i).dominantNormal_ne_zero 0) hw,
          ENNReal.toReal_ofReal (by positivity)]
        exact (one_le_div (abs_pos.mpr ((P.tile i).dominantNormal_ne_zero 0))).mpr
          ((P.tile i).abs_heightRow_le_one 0 _)
      · rw [indicator_of_notMem hw]
        exact measureReal_nonneg
    _ = volume.real (⋃ i, T i) := (measureReal_iUnion_fintype hd hm hfin).symm
    _ ≤ volume.real (Icc 0 s) := measureReal_mono (iUnion_subset hc) isCompact_Icc.measure_ne_top
    _ = s := by simp [measureReal_def, ENNReal.toReal_ofReal hs]
  have hk : hits.card < k := by exact_mod_cast count.trans_lt hsk
  change ∑ i, (F i).indicator (fun _ => (1 : ℝ)) w ≤ _
  have he : ∑ i, (F i).indicator (fun _ => (1 : ℝ)) w = (hits.card : ℝ) := by
    simp [hits, Set.indicator]
  rw [he]
  have h := Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt hk)
  push_cast at h
  linarith

/-- The sum of the actual complete-chord projection areas on any measurable set E
is at most (k − 1) times the area of E when the container has side below k. -/
theorem selected_footprint_count {n k : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s)
    (hs : 0 ≤ s) (hsk : s < k) {E : Set (Point 2)} (hEfin : volume E ≠ ⊤) :
    ∑ i, volume.real (E ∩ (P.tile i).completeChordFootprint ((P.tile i).dominantNormal 0)) ≤
      ((k : ℝ) - 1) * volume.real E := by
  classical
  let F (i : Fin n) := (P.tile i).completeChordFootprint ((P.tile i).dominantNormal 0)
  have hm (i) : MeasurableSet (F i) :=
    (P.tile i).measurableSet_completeChordFootprint ((P.tile i).dominantNormal_ne_zero 0)
  have hInt (i) : IntegrableOn ((F i).indicator (fun _ => (1 : ℝ))) E :=
    (integrableOn_const hEfin).indicator (hm i)
  calc
    _ = ∑ i, ∫ w in E, (F i).indicator (fun _ => (1 : ℝ)) w := by
      apply Finset.sum_congr rfl
      intro i _
      rw [setIntegral_indicator (hm i), setIntegral_const]
      simp [F]
    _ = ∫ w in E, ∑ i, (F i).indicator (fun _ => (1 : ℝ)) w :=
      (integral_finsetSum _ fun i _ => hInt i).symm
    _ ≤ ∫ _ in E, ((k : ℝ) - 1) :=
      integral_mono (integrable_finsetSum _ fun i _ => hInt i) (integrableOn_const hEfin)
        (P.line_chord_count hs hsk)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

private theorem volume_selected_box {k : ℕ} {E : Set (Point 2)} (hE : MeasurableSet E)
    (hsub : E ⊆ container 2 k) :
    volume.real (container 3 k ∩ Fin.tail ⁻¹' E) = (k : ℝ) * volume.real E := by
  let f (v : ℝ × Point 2) : Point 3 := Fin.cons v.1 v.2
  have hf : MeasurePreserving f := measurePreserving_verticalCoordinates
  have hm : Measurable (Fin.tail : Point 3 → Point 2) :=
    Measurable.of_eval fun (l : Fin 2) => measurable_pi_apply l.succ
  have he : f ⁻¹' (container 3 k ∩ Fin.tail ⁻¹' E) = Icc 0 (k : ℝ) ×ˢ E := by
    ext v
    change (Fin.cons v.1 v.2 ∈ container 3 k ∧
      Fin.tail (Fin.cons (α := fun _ : Fin 3 => ℝ) v.1 v.2) ∈ E) ↔ _
    rw [Fin.tail_cons]
    constructor
    · rintro ⟨h, hE'⟩
      exact ⟨⟨h.1 0, h.2 0⟩, hE'⟩
    · rintro ⟨ht, hw⟩
      exact ⟨⟨Fin.cases ht.1 (fun l => (hsub hw).1 l),
        Fin.cases ht.2 (fun l => (hsub hw).2 l)⟩, hw⟩
  have hmBox : MeasurableSet (container 3 k ∩ Fin.tail ⁻¹' E) :=
    measurableSet_Icc.inter (hE.preimage hm)
  rw [measureReal_def, ← hf.measure_preimage hmBox.nullMeasurableSet,
    he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
  rfl

/-- On a set E of vertical lines in the integer box, its area is paid for by the
integer-box waste, complete-chord lengths in excess of one, and partial chords.
Taking area at least k²/16 gives the selected-line count of Section 8. -/
theorem selected_chord_cost {n k : ℕ} {s : ℝ} (P : Packing 3 (Fin n) s)
    (hs : 0 ≤ s) (hsk : s < k) {E : Set (Point 2)} (hE : MeasurableSet E)
    (hsub : E ⊆ container 2 k) :
    let Z : Set (Point 3) := Fin.tail ⁻¹' E
    let j (i : Fin n) := (P.tile i).dominantNormal 0
    let R (i : Fin n) := (P.tile i).completeChordRegion (j i)
    let F (i : Fin n) := (P.tile i).completeChordFootprint (j i)
    volume.real E ≤ (k : ℝ) ^ 3 - n +
      ∑ i, ((volume.real (R i ∩ Z) - volume.real (E ∩ F i)) +
        volume.real (((P.tile i).openTile \ R i) ∩ Z)) := by
  classical
  dsimp only
  let Z : Set (Point 3) := Fin.tail ⁻¹' E
  let box := container 3 k ∩ Z
  let Q : Packing 3 (Fin n) (k : ℝ) := ⟨P.tile, fun i p hp =>
    ⟨(P.contained i hp).1, fun l => ((P.contained i hp).2 l).trans hsk.le⟩, P.disjoint⟩
  let T (i : Fin n) := (P.tile i).openTile
  let j (i : Fin n) := (P.tile i).dominantNormal 0
  let R (i : Fin n) := (P.tile i).completeChordRegion (j i)
  let F (i : Fin n) := (P.tile i).completeChordFootprint (j i)
  have hmZ : MeasurableSet Z :=
    hE.preimage (Measurable.of_eval fun (l : Fin 2) => measurable_pi_apply l.succ)
  have hEfin : volume E ≠ ⊤ := ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono hsub)
  have hc : box ⊆ Q.uncovered ∪ ⋃ i, (T i ∩ Z) := by
    intro p hp
    by_cases hu : p ∈ ⋃ i, T i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      exact Or.inr (mem_iUnion.mpr ⟨i, hi, hp.2⟩)
    · exact Or.inl ⟨hp.1, hu⟩
  have hfin : Q.uncovered ∪ ⋃ i, (T i ∩ Z) ⊆ container 3 k := by
    apply union_subset sdiff_subset
    exact iUnion_subset fun i => inter_subset_left.trans
      ((P.tile i).openTile_subset_closedTile.trans (Q.contained i))
  have hcover : (k : ℝ) * volume.real E ≤ (k : ℝ) ^ 3 - n + ∑ i, volume.real (T i ∩ Z) := by
    rw [← volume_selected_box hE hsub]
    calc
      _ ≤ volume.real (Q.uncovered ∪ ⋃ i, (T i ∩ Z)) :=
        measureReal_mono hc (ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono hfin))
      _ ≤ volume.real Q.uncovered + volume.real (⋃ i, (T i ∩ Z)) := measureReal_union_le _ _
      _ ≤ _ := by
        simpa only [Q.volumeReal_uncovered (Nat.cast_nonneg _), Fintype.card_fin] using
          add_le_add_right (a := volume.real Q.uncovered)
            (measureReal_iUnion_fintype_le (μ := volume) (fun i => T i ∩ Z))
  have hcost (i) : volume.real (T i ∩ Z) - volume.real (E ∩ F i) =
      (volume.real (R i ∩ Z) - volume.real (E ∩ F i)) + volume.real ((T i \ R i) ∩ Z) := by
    have he : (T i \ R i) ∩ Z = (T i ∩ Z) \ (R i ∩ Z) := by
      ext p
      simp only [mem_sdiff, mem_inter_iff]
      tauto
    have hr := (P.tile i).completeChordRegion_subset_openTile (j i)
    have hfi : volume (T i ∩ Z) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [T]) (measure_mono inter_subset_left)
    rw [he, measureReal_sdiff (inter_subset_inter_left Z hr)
      (((P.tile i).measurableSet_completeChordRegion _).inter hmZ) hfi]
    ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hcost i)
  rw [Finset.sum_sub_distrib] at hsum
  have hcount : ∑ i, volume.real (E ∩ F i) ≤ ((k : ℝ) - 1) * volume.real E :=
    P.selected_footprint_count hs hsk hEfin
  change volume.real E ≤ (k : ℝ) ^ 3 - n + ∑ i, ((volume.real (R i ∩ Z) -
    volume.real (E ∩ F i)) + volume.real ((T i \ R i) ∩ Z))
  linarith only [hsum, hcount, hcover]

end Packing
end SquarePacking.HypercubePacking

