module

public import SquarePacking.CubePacking.Sections.HorizontalSlices
public import SquarePacking.CubePacking.Sections.WallScore
public import SquarePacking.HypercubePacking.UniformBands
import SquarePacking.HypercubePacking.WallNeighborhood

/-! # Cap volume and section area near one wall

The section area is taken on the actual cutting plane, including both faces of
an axis-aligned tile. Integrating the ordered minors of this profile compares
a lower cap with a section a fixed distance above it.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking

namespace HypercubePacking.SectionProfile

/-- Integrating the two-by-two minor over shifts of at least `δ` compares two
cap-to-section ratios without dividing by either section area. -/
theorem OrderedMinors.integral_Iic_mul_le {f : ℝ → ℝ} (h : OrderedMinors f)
    (hi : Integrable f) {x y δ : ℝ} (hxy : x ≤ y) (hδ : 0 ≤ δ) :
    (∫ u in Iic (x - δ), f u) * f y ≤ f x * ∫ u in Iic (y - δ), f u := by
  have cap (z : ℝ) : (∫ v in Ici δ, f (z - v)) = ∫ u in Iic (z - δ), f u := by
    have he := (volume.measurePreserving_sub_left z).setIntegral_preimage_emb
      (measurableEmbedding_subLeft z) f (Iic (z - δ))
    simpa only [preimage_const_sub_Iic, sub_sub_cancel] using he
  have hprod := setIntegral_mono_on ((hi.comp_sub_left x).integrableOn.mul_const (f y))
    ((hi.comp_sub_left y).integrableOn.const_mul (f x)) measurableSet_Ici
    (fun v hv => by simpa only [sub_zero] using h hxy (hδ.trans hv))
  simpa only [integral_mul_const, integral_const_mul, cap] using hprod

end HypercubePacking.SectionProfile

namespace CubePacking.UnitCube

/-- Express the physical vertical axis as the first axis of the hypercube model. -/
private abbrev verticalChart (q : UnitCube) := HypercubePacking.UnitCube.inWallChart q (2 : Fin 3) 0

private theorem section_in_verticalChart (q : UnitCube) (z : ℝ) :
    volume.real (HypercubePacking.UnitCube.sectionAt (verticalChart q) z) =
      volume.real (q.sectionAt z) := by
  let e : (Fin 2 → ℝ) ≃ᵐ SquarePacking.Point := MeasurableEquiv.finTwoArrow
  let g := Prod.swap ∘ e
  have hg : MeasurePreserving g volume volume :=
    Measure.measurePreserving_swap.comp (volume_preserving_finTwoArrow ℝ)
  have he : HypercubePacking.UnitCube.sectionAt (verticalChart q) z = g ⁻¹' q.sectionAt z := by
    ext w
    simp only [HypercubePacking.UnitCube.sectionAt,
      HypercubePacking.UnitCube.closedTile_inWallChart, CubePacking.UnitCube.sectionAt,
      mem_preimage]
    have hp : HypercubePacking.wallChart (2 : Fin 3) 0 (Fin.cons z w) = atHeight z (g w) := by
      funext i
      fin_cases i <;> simp [HypercubePacking.wallChart, Equiv.swap_apply_def, atHeight, g, e]
      rfl
    rw [hp]
    exact Iff.rfl
  rw [he, measureReal_def, measureReal_def,
    hg.measure_preimage (q.measurableSet_sectionAt z).nullMeasurableSet]

private theorem sectionArea_eq_profile (q : UnitCube) (z : ℝ) :
    volume.real (q.sectionAt z) = (verticalChart q).sectionArea (z - q.center 2) := by
  rw [← section_in_verticalChart]
  simp [HypercubePacking.UnitCube.sectionArea, HypercubePacking.UnitCube.sectionDensity,
    verticalChart, HypercubePacking.UnitCube.inWallChart, measureReal_def]

private theorem lowerCap_eq_integral (q : UnitCube) (z : ℝ) :
    volume.real (q.lowerCap z) = ∫ u in Iic (z - q.center 2), (verticalChart q).sectionArea u := by
  let C := HypercubePacking.wallChart (2 : Fin 3) (0 : Point3)
  have he : (verticalChart q).closedTile ∩
      {p | p 0 - (verticalChart q).center 0 ∈ Iio (z - q.center 2)} = C ⁻¹' q.lowerCap z := by
    rw [HypercubePacking.UnitCube.closedTile_inWallChart, lowerCap, preimage_inter]
    congr 1
    ext p
    simp [C, HypercubePacking.wallChart, verticalChart, HypercubePacking.UnitCube.inWallChart]
  have hm := (HypercubePacking.measurePreserving_wallChart (2 : Fin 3) 0).measure_preimage
    ((q.isClosed_closedTile.measurableSet.inter (measurableSet_lt (measurable_pi_apply 2)
      (measurable_const (a := z)))).nullMeasurableSet)
  have hc := (verticalChart q).volumeReal_height_mem (S := Iio (z - q.center 2)) measurableSet_Iio
  rw [he, measureReal_def, show volume (C ⁻¹' q.lowerCap z) = volume (q.lowerCap z) from hm] at hc
  simpa only [measureReal_def, integral_Iic_eq_integral_Iio] using hc

/-- For a fixed nonnegative separation between cap and cutting plane, the
cap volume divided by the section area increases with the cutting height.
The cross-multiplied statement also holds for empty or degenerate sections. -/
theorem lowerCap_mul_section_le (q : UnitCube) {s t δ : ℝ} (hst : s ≤ t) (hδ : 0 ≤ δ) :
    volume.real (q.lowerCap (s - δ)) * volume.real (q.sectionAt t) ≤
      volume.real (q.sectionAt s) * volume.real (q.lowerCap (t - δ)) := by
  rw [lowerCap_eq_integral, lowerCap_eq_integral, sectionArea_eq_profile, sectionArea_eq_profile]
  simpa only [sub_right_comm s δ, sub_right_comm t δ] using
    (verticalChart q).orderedMinors_sectionArea.integral_Iic_mul_le
      (verticalChart q).integrable_sectionArea (sub_le_sub_right hst (q.center 2)) hδ

/-- Moving the test plane toward the bottom preserves an upper bound on the
cap-to-section ratio. Only the section at the tested height must be positive. -/
theorem lowerCap_le_of_test_height (q : UnitCube) {s t δ C : ℝ} (hst : s ≤ t) (hδ : 0 ≤ δ)
    (ht : 0 < volume.real (q.sectionAt t))
    (htest : volume.real (q.lowerCap (t - δ)) ≤ C * volume.real (q.sectionAt t)) :
    volume.real (q.lowerCap (s - δ)) ≤ C * volume.real (q.sectionAt s) := by
  apply (mul_le_mul_iff_left₀ ht).mp
  calc
    _ ≤ _ := q.lowerCap_mul_section_le hst hδ
    _ ≤ volume.real (q.sectionAt s) * (C * volume.real (q.sectionAt t)) :=
      mul_le_mul_of_nonneg_left htest measureReal_nonneg
    _ = _ := by ring

private theorem cap_mono (q : UnitCube) {s t : ℝ} (hst : s ≤ t) :
    volume.real (q.lowerCap s) ≤ volume.real (q.lowerCap t) := by
  exact measureReal_mono (fun p hp => ⟨hp.1, lt_of_lt_of_le hp.2 hst⟩)
    (measure_ne_top_of_subset inter_subset_left (by simp : volume q.closedTile ≠ ∞))

private theorem lowerCap_center_eq_half (q : UnitCube) :
    volume.real (q.lowerCap (q.center 2)) = 1 / 2 := by
  let Q := verticalChart q
  have split := intervalIntegral.integral_Iic_add_Ioi
    (Q.integrable_sectionArea.integrableOn (s := Iic 0)) Q.integrable_sectionArea.integrableOn
  rw [← integral_Ici_eq_integral_Ioi, show (∫ u in Ici 0, Q.sectionArea u) = 1 / 2
    from Q.integral_sectionDensity_half,
    show (∫ u, Q.sectionArea u) = 1 from Q.integral_sectionDensity] at split
  rw [lowerCap_eq_integral, sub_self]
  linarith only [split]

private theorem cap_add_above (q : UnitCube) (s : ℝ) :
    volume.real (q.lowerCap s) + volume.real (q.closedTile ∩ {p | s ≤ p 2}) = 1 := by
  have hm := q.isClosed_closedTile.measurableSet.inter
    (measurableSet_le (measurable_const (a := s)) (measurable_pi_apply 2))
  have hd : Disjoint (q.lowerCap s) (q.closedTile ∩ {p | s ≤ p 2}) :=
    disjoint_left.mpr fun p hp ht => (show p 2 < s from hp.2).not_ge (show s ≤ p 2 from ht.2)
  have he : q.lowerCap s ∪ (q.closedTile ∩ {p | s ≤ p 2}) = q.closedTile := by
    ext p
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (lt_or_ge (p 2) s).elim (fun hz => Or.inl ⟨h, hz⟩) (fun hz => Or.inr ⟨h, hz⟩)⟩
  have finite : volume q.closedTile ≠ ∞ := by simp
  rw [← measureReal_union hd hm (measure_ne_top_of_subset inter_subset_left finite)
    (measure_ne_top_of_subset inter_subset_left finite), he, measureReal_def, q.volume_closedTile,
    ENNReal.toReal_one]

/-- The half-score at height one extends to every plane between height one
half and height one above the supporting wall. -/
theorem lowerCap_le_half_add_section (q : UnitCube) (hw : ∀ p ∈ q.closedTile, 0 ≤ p 2)
    {s : ℝ} (hs : 1 / 2 ≤ s) (hs' : s ≤ 1) :
    volume.real (q.lowerCap s) ≤ 1 / 2 + (s - 1 / 2) * volume.real (q.sectionAt s) := by
  rcases le_total s (q.center 2) with hc | hc
  · have h := (q.cap_mono hc).trans_eq q.lowerCap_center_eq_half
    linarith only [h, mul_nonneg (sub_nonneg.mpr hs)
      (measureReal_nonneg (μ := volume) (s := q.sectionAt s))]
  let Q := verticalChart q
  let u := s - q.center 2
  let v := 1 - q.center 2
  have hu : 0 ≤ u := sub_nonneg.mpr hc
  have huv : u ≤ v := sub_le_sub_right hs' _
  have mono := Q.antitoneOn_sectionArea hu (hu.trans huv) huv
  have slab := intervalIntegral.integral_mono_on huv
    (intervalIntegrable_const (c := Q.sectionArea v)) Q.integrable_sectionArea.intervalIntegrable
    (fun a ha => Q.antitoneOn_sectionArea (hu.trans ha.1) (hu.trans huv) ha.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, ← intervalIntegral.integral_Iic_sub_Iic
    Q.integrable_sectionArea.integrableOn Q.integrable_sectionArea.integrableOn] at slab
  change (v - u) * Q.sectionArea v ≤
    (∫ t in Iic v, Q.sectionArea t) - ∫ t in Iic u, Q.sectionArea t at slab
  have hhalf := q.half_le_boundaryScore hw (hc.trans hs')
  unfold boundaryScore at hhalf
  have hcap := q.cap_add_above 1
  rw [sectionArea_eq_profile] at hhalf
  rw [lowerCap_eq_integral] at hcap
  rw [lowerCap_eq_integral, sectionArea_eq_profile]
  have hscale := mul_le_mul_of_nonneg_left mono (sub_nonneg.mpr hs)
  dsimp only [v, u, Q] at slab hscale
  linarith only [slab, hhalf, hcap, hscale]

/-- A section containing a unit square has area at least one. -/
theorem one_le_section_of_containsSquare (q : UnitCube) {r : ℝ} (hr : q.containsSquareAt r) :
    1 ≤ volume.real (q.sectionAt r) := by
  obtain ⟨u, hu⟩ := hr
  have h := measureReal_mono (μ := volume) hu (q.section_finite r)
  simpa only [measureReal_def, UnitSquare.volume_closedTile, ENNReal.toReal_one] using h

/-- Good branch of the half-strip certificate. -/
theorem halfStrip_of_containsSquare (q : UnitCube) (hw : ∀ p ∈ q.closedTile, 0 ≤ p 2)
    (hr : q.containsSquareAt (17 / 20)) :
    31 * volume.real (q.lowerCap (1 / 2)) ≤ 25 / 2 + 3 * volume.real (q.sectionAt (17 / 20)) := by
  have h := q.lowerCap_le_half_add_section hw (by norm_num : (1 : ℝ) / 2 ≤ 1 / 2) (by norm_num)
  linarith only [h, q.one_le_section_of_containsSquare hr]

/-- Good branch of the one-plane certificate. -/
theorem onePlane_of_containsSquare (q : UnitCube) (hw : ∀ p ∈ q.closedTile, 0 ≤ p 2)
    (hr : q.containsSquareAt (17 / 20)) :
    volume.real (q.lowerCap (17 / 20)) ≤
      27 / 70 * volume.real (q.sectionAt (17 / 20)) + 13 / 28 := by
  have h := q.lowerCap_le_half_add_section hw (by norm_num : (1 : ℝ) / 2 ≤ 17 / 20) (by norm_num)
  linarith only [h, q.one_le_section_of_containsSquare hr]

/-- When the cutting plane is below the center, section area increases up to
that plane. The cap volume is at most its depth times its final section area. -/
theorem lowerCap_le_depth_mul_section (q : UnitCube) {m z : ℝ}
    (hm : ∀ p ∈ q.closedTile, m ≤ p 2) (hz : z ≤ q.center 2) :
    volume.real (q.lowerCap z) ≤ max (z - m) 0 * volume.real (q.sectionAt z) := by
  have emptyAt {t : ℝ} (ht : t ≤ m) : q.lowerCap t = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun p hp =>
      (show p 2 < t from hp.2).not_ge (ht.trans (hm p hp.1))
  rcases le_total z m with h | h
  · simp [emptyAt h, max_eq_right (sub_nonpos.mpr h)]
  let Q := verticalChart q
  let u := m - q.center 2
  let v := z - q.center 2
  have huv : u ≤ v := sub_le_sub_right h _
  have hv : v ≤ 0 := sub_nonpos.mpr hz
  have even (t : ℝ) : Q.sectionArea (-t) = Q.sectionArea t :=
    congrArg ENNReal.toReal (Q.sectionDensity_neg t)
  have slab := intervalIntegral.integral_mono_on huv Q.integrable_sectionArea.intervalIntegrable
    (intervalIntegrable_const (c := Q.sectionArea v)) (fun a ha => by
      rw [← even a, ← even v]
      exact Q.antitoneOn_sectionArea (neg_nonneg.mpr hv) (neg_nonneg.mpr (ha.2.trans hv))
        (neg_le_neg ha.2))
  rw [intervalIntegral.integral_const, smul_eq_mul, ← intervalIntegral.integral_Iic_sub_Iic
    Q.integrable_sectionArea.integrableOn Q.integrable_sectionArea.integrableOn] at slab
  have mzero := q.lowerCap_eq_integral m
  rw [emptyAt le_rfl, measureReal_empty] at mzero
  rw [lowerCap_eq_integral, sectionArea_eq_profile, max_eq_left (sub_nonneg.mpr h)]
  dsimp only [Q, u, v] at slab
  linarith only [slab, mzero]

/-- A test also propagates through a zero-area section. In that case the
tested cap and every earlier cap have volume zero. -/
theorem lowerCap_bound_of_test (q : UnitCube) {s t δ C : ℝ} (hst : s ≤ t) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) (htest : volume.real (q.lowerCap (t - δ)) ≤ C * volume.real (q.sectionAt t)) :
    volume.real (q.lowerCap (s - δ)) ≤ C * volume.real (q.sectionAt s) := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := q.sectionAt t)) with ht | ht
  · rw [← ht, mul_zero] at htest
    exact ((q.cap_mono (sub_le_sub_right hst δ)).trans htest).trans
      (mul_nonneg hC measureReal_nonneg)
  · exact q.lowerCap_le_of_test_height hst hδ ht htest

/-- The central section has area at least one. Propagating its half-volume
bound down to a parallel plane gives the lower-cap estimate with no subdivision. -/
theorem lowerCap_le_half_section (q : UnitCube) {s : ℝ} (hs : s ≤ q.center 2) :
    volume.real (q.lowerCap s) ≤ volume.real (q.sectionAt s) / 2 := by
  have peak : 1 ≤ volume.real (q.sectionAt (q.center 2)) := by
    rw [sectionArea_eq_profile, sub_self]
    exact (verticalChart q).one_le_sectionArea_zero
  have center : volume.real (q.lowerCap (q.center 2 - 0)) ≤
      1 / 2 * volume.real (q.sectionAt (q.center 2)) := by
    rw [sub_zero, lowerCap_center_eq_half]
    linarith only [peak]
  simpa only [sub_zero, one_div, div_eq_mul_inv, one_mul, mul_comm] using
    q.lowerCap_le_of_test_height hs le_rfl (lt_of_lt_of_le zero_lt_one peak) center

end CubePacking.UnitCube

end SquarePacking
