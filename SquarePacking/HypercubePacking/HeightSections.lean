module

public import SquarePacking.HypercubePacking.CapProfile
public import SquarePacking.HypercubePacking.HeightMoments
public import SquarePacking.HypercubePacking.Strip
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral

/-! # Horizontal sections as the density of physical height -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking.UnitCube

variable {m : ℕ} (q : UnitCube (m + 1))

/-- The section volume at displacement `s` from the physical center of the tile. -/
def sectionDensity (s : ℝ) : ℝ≥0∞ := volume (q.sectionAt (q.center 0 + s))

private def sectionCoordinates (v : ℝ × Point m) : Point (m + 1) :=
  Fin.cons (q.center 0 + v.1) v.2

private theorem measurePreserving_sectionCoordinates : MeasurePreserving q.sectionCoordinates := by
  have h : MeasurePreserving (fun v : ℝ × Point m =>
      Fin.cons (α := fun _ : Fin (m + 1) => ℝ) v.1 v.2) := by
    convert (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm _ using 1
    funext v
    exact (Fin.insertNth_zero' v.1 v.2).symm
  exact h.comp ((measurePreserving_add_left volume (q.center 0)).prod (MeasurePreserving.id volume))

theorem measurable_sectionDensity : Measurable q.sectionDensity :=
  measurable_measure_prodMk_left
    (q.isClosed_closedTile.measurableSet.preimage q.measurePreserving_sectionCoordinates.measurable)

/-- Fubini identifies the pointwise geometric section profile with a density
of the centered height of a point uniformly distributed in the tile. -/
theorem map_height_eq_withDensity :
    (volume.restrict q.closedTile).map (fun p : Point (m + 1) => p 0 - q.center 0) =
      volume.withDensity q.sectionDensity := by
  ext S hS
  have hh : Measurable (fun p : Point (m + 1) => p 0 - q.center 0) := by fun_prop
  have hT := (hS.preimage hh).inter q.isClosed_closedTile.measurableSet
  rw [Measure.map_apply hh hS, Measure.restrict_apply (hS.preimage hh),
    ← q.measurePreserving_sectionCoordinates.measure_preimage hT.nullMeasurableSet,
    Measure.volume_eq_prod,
    Measure.prod_apply (hT.preimage q.measurePreserving_sectionCoordinates.measurable),
    withDensity_apply _ hS, ← lintegral_indicator hS]
  apply lintegral_congr
  intro z
  classical
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    apply congrArg volume
    ext u
    simp [sectionCoordinates, sectionAt, hz, Set.preimage]
  · rw [indicator_of_notMem hz]
    calc
      _ = volume (∅ : Set (Point m)) := by
        apply congrArg volume
        ext u
        simp [sectionCoordinates, hz, Set.preimage]
      _ = 0 := measure_empty

/-- Every geometric height profile has total mass one, including axis-parallel
tiles whose profile jumps at its end faces. -/
theorem lintegral_sectionDensity : ∫⁻ s, q.sectionDensity s = 1 := by
  have h := congrArg (fun μ : Measure ℝ => μ univ) q.map_height_eq_withDensity
  have hh : Measurable (fun p : Point (m + 1) => p 0 - q.center 0) := by fun_prop
  simpa [Measure.map_apply hh, withDensity_apply] using h.symm

private theorem reflect_mem (p : Point (m + 1)) :
    q.center + q.center - p ∈ q.closedTile ↔ p ∈ q.closedTile := by
  have he : q.coord (q.center + q.center - p) = -q.coord p := by
    simp only [coord, show q.center + q.center - p - q.center = -(p - q.center) by abel, map_neg]
  simp only [mem_closedTile, he, Pi.neg_apply, abs_neg]

/-- Opposite sections have the same area, including at support endpoints. -/
theorem sectionDensity_neg (s : ℝ) : q.sectionDensity (-s) = q.sectionDensity s := by
  let c : Point m := fun j => q.center j.succ + q.center j.succ
  have he : (fun y : Point m => c - y) ⁻¹' q.sectionAt (q.center 0 + s) =
      q.sectionAt (q.center 0 + -s) := by
    ext u
    let p : Point (m + 1) := Fin.cons (q.center 0 + -s) u
    have hp : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (q.center 0 + s) (c - u) =
        q.center + q.center - p := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [p]
      · rfl
    change Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (q.center 0 + s) (c - u) ∈ q.closedTile ↔
      p ∈ q.closedTile
    rw [hp, q.reflect_mem]
  exact (congrArg volume he.symm).trans ((volume : Measure (Point m)).measurePreserving_sub_left c
    |>.measure_preimage (q.measurableSet_sectionAt _).nullMeasurableSet)

private theorem sectionDensity_ae_finite : ∀ᵐ s, q.sectionDensity s < ∞ :=
  ae_lt_top q.measurable_sectionDensity (by rw [q.lintegral_sectionDensity]; norm_num)

theorem integral_sectionDensity : ∫ s, (q.sectionDensity s).toReal = 1 := by
  rw [integral_toReal q.measurable_sectionDensity.aemeasurable q.sectionDensity_ae_finite,
    q.lintegral_sectionDensity, ENNReal.toReal_one]

theorem integral_sectionDensity_half : ∫ s in Ici 0, (q.sectionDensity s).toReal = 1 / 2 := by
  have he (s : ℝ) : q.sectionDensity |s| = q.sectionDensity s := by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, q.sectionDensity_neg]
  have h := integral_comp_abs (f := fun s => (q.sectionDensity s).toReal)
  simp_rw [he] at h
  rw [q.integral_sectionDensity] at h
  rw [integral_Ici_eq_integral_Ioi]
  linarith

/-- The squared-height integral of the geometric profile is exactly `1/12`. -/
theorem secondMoment_sectionDensity :
    ∫ s, s ^ 2 * (q.sectionDensity s).toReal = 1 / 12 := by
  let μ := volume.withDensity q.sectionDensity
  have hm : MeasurePreserving (fun p : Point (m + 1) => p 0 - q.center 0)
      (volume.restrict q.closedTile) μ := ⟨by fun_prop, q.map_height_eq_withDensity⟩
  have hint (g : ℝ → ℝ) : ∫ s, g s ∂μ = ∫ s, (q.sectionDensity s).toReal * g s :=
    integral_withDensity_eq_integral_toReal_smul q.measurable_sectionDensity
      q.sectionDensity_ae_finite g
  have hmean : ∫ s, id s ∂μ = 0 := by
    rw [hint]
    have h := integral_neg_eq_self (μ := (volume : Measure ℝ))
      (fun s => (q.sectionDensity s).toReal * s)
    simp_rw [q.sectionDensity_neg, mul_neg] at h
    rw [integral_neg] at h
    simp only [id_eq]
    linarith
  have hv := hm.variance_fun_comp (f := id) aemeasurable_id
  change variance (fun p : Point (m + 1) => p 0 - q.center 0) (volume.restrict q.closedTile) =
    variance id μ at hv
  rw [q.height_variance, variance_eq_integral aemeasurable_id, hmean, hint] at hv
  simpa only [id_eq, sub_zero, mul_comm] using hv.symm

/-- The real volume of a section at signed displacement from the center. -/
abbrev sectionArea (s : ℝ) : ℝ := (q.sectionDensity s).toReal

theorem integrable_sectionArea : Integrable q.sectionArea := by
  by_contra h
  have hmass := q.integral_sectionDensity
  rw [integral_undef h] at hmass
  norm_num at hmass

/-- A slab of the tile has volume equal to the integral of the geometric
section area over the corresponding centered heights. -/
theorem volumeReal_height_mem {S : Set ℝ} (hS : MeasurableSet S) :
    volume.real (q.closedTile ∩ {p | p 0 - q.center 0 ∈ S}) = ∫ s in S, q.sectionArea s := by
  have h := congrArg (fun μ : Measure ℝ => (μ S).toReal) q.map_height_eq_withDensity
  have hh : Measurable (fun p : Point (m + 1) => p 0 - q.center 0) := by fun_prop
  rw [Measure.map_apply hh hS, Measure.restrict_apply (hS.preimage hh), withDensity_apply _ hS] at h
  rw [measureReal_def, inter_comm]
  unfold sectionArea
  rw [integral_toReal q.measurable_sectionDensity.aemeasurable
    (ae_restrict_of_ae q.sectionDensity_ae_finite)]
  exact h

/-- The variance and total mass force a unimodal section profile to peak at one or higher. -/
theorem one_le_sectionArea_zero_of_antitone (hm : AntitoneOn q.sectionArea (Ici 0)) :
    1 ≤ q.sectionArea 0 := by
  have h₂ : Integrable (fun v => v ^ 2 * (q.sectionDensity v).toReal) := by
    by_contra h
    have := q.secondMoment_sectionDensity
    rw [integral_undef h] at this
    norm_num at this
  have hmax (v : ℝ) : (q.sectionDensity v).toReal ≤ (q.sectionDensity 0).toReal := by
    rcases le_total 0 v with hv | hv
    · exact hm le_rfl hv hv
    · simpa only [sectionArea, q.sectionDensity_neg] using
        hm le_rfl (neg_nonneg.mpr hv) (neg_nonneg.mpr hv)
  exact SectionProfile.one_le_peak q.integrable_sectionArea h₂
    (fun _ => ENNReal.toReal_nonneg) hmax
    q.integral_sectionDensity q.secondMoment_sectionDensity

/-- Cap compensation for a tile from its profile's monotonicity and log-concavity. -/
theorem cap_le_of_logConcave (hm : AntitoneOn q.sectionArea (Ici 0))
    (hl : ConcaveOn ℝ {s | 0 ≤ s ∧ 0 < q.sectionArea s} (fun s => Real.log (q.sectionArea s)))
    {s : ℝ} (hs : 0 ≤ s) : ∫ v in Ici 0, q.sectionArea (s + v) ≤ q.sectionArea s / 2 :=
  SectionProfile.cap_compensation q.integrable_sectionArea (fun _ => ENNReal.toReal_nonneg)
    hm hl (q.one_le_sectionArea_zero_of_antitone hm) q.integral_sectionDensity_half hs

/-- Each cap compensated by its base section gives the full central strip score. -/
theorem centralScore_one_of_cap {k : ℕ} (hlow : 1 ≤ q.center 0)
    (hhigh : q.center 0 ≤ (k : ℝ) - 1)
    (cap : ∀ {s : ℝ}, 0 ≤ s → ∫ v in Ici 0, q.sectionArea (s + v) ≤ q.sectionArea s / 2) :
    1 ≤ q.centralScore k := by
  let a := 1 - q.center 0
  let b := (k : ℝ) - 1 - q.center 0
  have ha : a ≤ 0 := sub_nonpos.mpr hlow
  have hb : 0 ≤ b := sub_nonneg.mpr hhigh
  have upper (s : ℝ) (hs : 0 ≤ s) : ∫ v in Ioi s, q.sectionArea v ≤ q.sectionArea s / 2 := by
    have h := (measurePreserving_add_left volume s).setIntegral_preimage_emb
      (Homeomorph.addLeft s).measurableEmbedding q.sectionArea (Ici s)
    have he : (fun u : ℝ => s + u) ⁻¹' Ici s = Ici 0 := by ext u; simp
    rw [he, integral_Ici_eq_integral_Ioi] at h
    rw [← integral_Ici_eq_integral_Ioi, ← h, ← integral_Ici_eq_integral_Ioi]
    exact cap hs
  have hneg (v : ℝ) : q.sectionArea (-v) = q.sectionArea v :=
    congrArg ENNReal.toReal (q.sectionDensity_neg v)
  have hlcap := upper (-a) (neg_nonneg.mpr ha)
  have hreflect := integral_comp_neg_Iic a q.sectionArea
  simp_rw [hneg] at hreflect
  rw [← hreflect, hneg] at hlcap
  have hsplit := intervalIntegral.integral_interval_add_Ioi
    (q.integrable_sectionArea.integrableOn (s := Ioi a))
    (q.integrable_sectionArea.integrableOn (s := Ioi b))
  rw [intervalIntegral.integral_of_le (ha.trans hb), ← integral_Icc_eq_integral_Ioc] at hsplit
  have hwhole := intervalIntegral.integral_Iic_add_Ioi
    (q.integrable_sectionArea.integrableOn (s := Iic a)) q.integrable_sectionArea.integrableOn
  rw [show ∫ s, q.sectionArea s = 1 from q.integral_sectionDensity] at hwhole
  have hslab := q.volumeReal_height_mem (measurableSet_Icc (a := a) (b := b))
  have he : {p : Point (m + 1) | p 0 - q.center 0 ∈ Icc a b} =
      {p | p 0 ∈ Icc 1 ((k : ℝ) - 1)} := by
    ext p
    simp [a, b]
  rw [he] at hslab
  have harea (z : ℝ) : q.sectionArea (z - q.center 0) = volume.real (q.sectionAt z) := by
    simp [sectionArea, sectionDensity, measureReal_def]
  have hucap := upper b hb
  change _ ≤ q.sectionArea (1 - q.center 0) / 2 at hlcap
  change _ ≤ q.sectionArea ((k : ℝ) - 1 - q.center 0) / 2 at hucap
  rw [harea] at hlcap hucap
  unfold centralScore
  linarith only [hwhole, hsplit, hlcap, hucap, hslab]

/-- Central strip score from the log-concavity criterion. -/
theorem centralScore_one_of_logConcave {k : ℕ} (hlow : 1 ≤ q.center 0)
    (hhigh : q.center 0 ≤ (k : ℝ) - 1)
    (hm : AntitoneOn q.sectionArea (Ici 0))
    (hl : ConcaveOn ℝ {s | 0 ≤ s ∧ 0 < q.sectionArea s} (fun s => Real.log (q.sectionArea s))) :
    1 ≤ q.centralScore k :=
  q.centralScore_one_of_cap hlow hhigh (q.cap_le_of_logConcave hm hl)

end SquarePacking.HypercubePacking.UnitCube
