module

public import SquarePacking.HypercubePacking.SectionProjection
public import SquarePacking.HypercubePacking.IntervalConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Bands in a product of centered unit intervals

The band volume is the concentration function of a sum of independent
uniform coordinates. Integrating one coordinate gives a moving average
of the lower-dimensional band volume.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking

namespace UniformBand

variable {m : ℕ}

/-- The points in the unit cube whose weighted sum lies within `r` of `s`. -/
def band (a : Point m) (r s : ℝ) : Set (Point m) :=
  {v | (∀ i, |v i| ≤ 1 / 2) ∧ |s - ∑ i, a i * v i| ≤ r}

private theorem closed_family (a : Point m) (r : ℝ) :
    IsClosed {p : ℝ × Point m | p.2 ∈ band a r p.1} := by
  change IsClosed ({p : ℝ × Point m | ∀ i, |p.2 i| ≤ 1 / 2} ∩
    {p | |p.1 - ∑ i, a i * p.2 i| ≤ r})
  rw [show {p : ℝ × Point m | ∀ i, |p.2 i| ≤ 1 / 2} =
    ⋂ i, {p : ℝ × Point m | |p.2 i| ≤ 1 / 2} by ext; simp]
  exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem isClosed_band (a : Point m) (r s : ℝ) : IsClosed (band a r s) :=
  (closed_family a r).preimage (continuous_const.prodMk continuous_id)

theorem volume_band_le_one (a : Point m) (r s : ℝ) : volume (band a r s) ≤ 1 := by
  let B := Icc (fun _ : Fin m => -(1/2 : ℝ)) (fun _ => 1/2)
  have h : band a r s ⊆ B := fun v hv =>
    ⟨fun i => (abs_le.mp (hv.1 i)).1, fun i => (abs_le.mp (hv.1 i)).2⟩
  have hB : volume B = 1 := by simp [B, Real.volume_Icc_pi]; norm_num
  exact (measure_mono h).trans_eq hB

/-- Probability that the weighted sum of independent centered uniforms lies in the band. -/
def mass (a : Point m) (r s : ℝ) := volume.real (band a r s)

theorem mass_nonneg (a : Point m) (r s : ℝ) : 0 ≤ mass a r s := ENNReal.toReal_nonneg

theorem mass_le_one (a : Point m) (r s : ℝ) : mass a r s ≤ 1 := by
  simpa [mass, measureReal_def] using
    ENNReal.toReal_mono ENNReal.one_ne_top (volume_band_le_one a r s)

theorem measurable_mass (a : Point m) (r : ℝ) : Measurable (mass a r) :=
  (measurable_measure_prodMk_left (ν := volume) (closed_family a r).measurableSet).ennreal_toReal

theorem mass_neg (a : Point m) (r s : ℝ) : mass a r (-s) = mass a r s := by
  have he : band a r (-s) = (fun v : Point m => -v) ⁻¹' band a r s := by
    ext v
    simp only [band, mem_ofPred_eq, mem_preimage, Pi.neg_apply, abs_neg, mul_neg,
      Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [show -s - ∑ i, a i * v i = -(s + ∑ i, a i * v i) by ring, abs_neg]
  have hn : MeasurePreserving (fun v : Point m => -v) := by
    simpa using (volume : Measure (Point m)).measurePreserving_sub_left 0
  rw [mass, he, measureReal_def, hn.measure_preimage
    (isClosed_band a r s).measurableSet.nullMeasurableSet]
  rfl

private theorem measurePreserving_cons :
    MeasurePreserving (fun p : ℝ × Point m =>
      Fin.cons (α := fun _ : Fin (m + 1) => ℝ) p.1 p.2) := by
  convert (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm _ using 1
  funext p
  exact (Fin.insertNth_zero' p.1 p.2).symm

theorem mass_succ (a : Point (m + 1)) (r s : ℝ) :
    mass a r s = ∫ u in (-(1/2 : ℝ))..(1/2),
      mass (Fin.tail a) r (s - a 0 * u) := by
  let e := fun p : ℝ × Point m => Fin.cons (α := fun _ : Fin (m + 1) => ℝ) p.1 p.2
  let I := Icc (-(1/2 : ℝ)) (1/2)
  have hsplit (u : ℝ) : (Prod.mk u) ⁻¹' (e ⁻¹' band a r s) =
      if u ∈ I then band (Fin.tail a) r (s-a 0*u) else ∅ := by
    ext v
    by_cases hu : u ∈ I
    · simp only [ite_eq_left hu, mem_preimage, e, band, mem_ofPred_eq, Fin.forall_fin_succ,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail, ← sub_sub,
        abs_le.mpr hu, true_and]
    · have hu' : ¬ |u| ≤ 1/2 := fun h => hu (abs_le.mp h)
      simp only [ite_eq_right hu, mem_empty_iff_false, mem_preimage, e, band,
        mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, hu', false_and]
  have hm := (isClosed_band a r s).measurableSet
  have he : MeasurePreserving e := measurePreserving_cons
  rw [mass, measureReal_def, ← he.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (hm.preimage he.measurable)]
  simp_rw [hsplit]
  have hfun : (fun u => volume (if u ∈ I then band (Fin.tail a) r (s-a 0*u) else ∅)) =
      I.indicator (fun u => volume (band (Fin.tail a) r (s-a 0*u))) := by
    funext u; by_cases h : u ∈ I <;> simp [h]
  rw [hfun, lintegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc, ← integral_toReal]
  · rfl
  · exact ((measurable_measure_prodMk_left (ν := volume)
      (closed_family (Fin.tail a) r).measurableSet).comp
        (show Measurable (fun u : ℝ => s - a 0 * u) by fun_prop)).aemeasurable
  · exact ae_of_all _ fun u => (volume_band_le_one _ _ _).trans_lt (by simp)

/-- With a nonzero first coefficient, conditioning integrates over an interval of
length equal to its absolute value. Both signs give the same moving average. -/
theorem mass_succ_of_ne (a : Point (m + 1)) (ha : a 0 ≠ 0) (r s : ℝ) :
    mass a r s = |a 0|⁻¹ * ∫ u in (s - |a 0| / 2)..(s + |a 0| / 2),
      mass (Fin.tail a) r u := by
  rw [mass_succ]
  simp_rw [show ∀ u : ℝ, s - a 0 * u = (-a 0) * u + s by intro u; ring]
  rw [intervalIntegral.integral_comp_mul_add _ (neg_ne_zero.mpr ha), smul_eq_mul]
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h]
    congr 2 <;> ring
  · rw [abs_of_pos h, intervalIntegral.integral_symm, inv_neg, neg_mul_neg]
    congr 2 <;> ring

theorem orderedMinors_mass (a : Point m) (r : ℝ) : SectionProfile.OrderedMinors (mass a r) := by
  induction m with
  | zero =>
    have he : mass a r = (fun s => if |s| ≤ r then 1 else 0) := by
      funext s
      by_cases h : |s| ≤ r
      · have hB : band a r s = univ := by ext v; simp [band, h]
        simp [mass, hB, h, measureReal_def, volume_pi]
      · have hB : band a r s = ∅ := by ext v; simp [band, h]
        simp [mass, hB, h]
    rw [he]
    exact SectionProfile.orderedMinors_interval r
  | succ m ih =>
    by_cases h : a 0 = 0
    · have he : mass a r = mass (Fin.tail a) r := by
        funext s; rw [mass_succ]; simp [h]; ring
      rw [he]; exact ih _
    · have he := funext (mass_succ_of_ne a h r)
      rw [he]
      exact ((ih (Fin.tail a)).movingIntegral (measurable_mass _ _)
        (fun t => by rw [abs_of_nonneg (mass_nonneg ..)]; exact mass_le_one ..)
        (by positivity)).const_mul _

theorem antitoneOn_mass (a : Point m) (r : ℝ) : AntitoneOn (mass a r) (Ici 0) :=
  (orderedMinors_mass a r).antitoneOn (mass_nonneg a r) (mass_neg a r)

end UniformBand

namespace UnitCube

variable {m : ℕ} (q : UnitCube (m + 1))

theorem exists_heightRow_ne_zero : ∃ j, q.heightRow 0 j ≠ 0 := by
  by_contra! h
  have he := q.sum_sq_heightRow 0
  simp [h] at he

/-- Ordered minors of the actual geometric section profile, for every orientation. -/
theorem orderedMinors_sectionArea : SectionProfile.OrderedMinors q.sectionArea := by
  obtain ⟨j, hj⟩ := q.exists_heightRow_ne_zero
  have he : q.sectionArea = (fun s => |q.heightRow 0 j|⁻¹ *
      UniformBand.mass (j.removeNth (q.heightRow 0)) (|q.heightRow 0 j|/2) s) := by
    funext s
    rw [sectionArea, q.sectionDensity_eq_band j hj, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]
    rfl
  rw [he]
  exact (UniformBand.orderedMinors_mass ..).const_mul _

theorem antitoneOn_sectionArea : AntitoneOn q.sectionArea (Ici 0) :=
  q.orderedMinors_sectionArea.antitoneOn (fun _ => ENNReal.toReal_nonneg)
    (fun s => congrArg ENNReal.toReal (q.sectionDensity_neg s))

/-- Every central hyperplane section of a unit hypercube has volume at least one. -/
theorem one_le_sectionArea_zero : 1 ≤ q.sectionArea 0 :=
  q.one_le_sectionArea_zero_of_antitone q.antitoneOn_sectionArea

/-- A cap costs at most half the area of its base in every dimension and orientation. -/
theorem cap_le_half_section {s : ℝ} (hs : 0 ≤ s) :
    ∫ v in Ici 0, q.sectionArea (s + v) ≤ q.sectionArea s / 2 :=
  SectionProfile.cap_compensation_of_shift q.integrable_sectionArea (fun _ => ENNReal.toReal_nonneg)
    q.orderedMinors_sectionArea.shift_mul_le q.one_le_sectionArea_zero
    q.integral_sectionDensity_half hs

/-- A tile whose center lies between the two strip planes pays a full unit. -/
theorem one_le_centralScore {k : ℕ} (hl : 1 ≤ q.center 0) (hu : q.center 0 ≤ (k : ℝ) - 1) :
    1 ≤ q.centralScore k :=
  q.centralScore_one_of_cap hl hu q.cap_le_half_section

end UnitCube

end SquarePacking.HypercubePacking
