module

public import SquarePacking.HypercubePacking.UniformBands
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Bounds on intervals for a weighted sum of uniform coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace SquarePacking.HypercubePacking.UniformBand

variable {m : ℕ}

/-- Half the width of the support of the sum. -/
def radius (a : Point m) : ℝ := (∑ i, |a i|) / 2

theorem radius_nonneg (a : Point m) : 0 ≤ radius a := by unfold radius; positivity

theorem radius_pos {a : Point m} (ha : a ≠ 0) : 0 < radius a := by
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => |a i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  unfold radius
  linarith [abs_pos.mpr hj]

theorem abs_sum_le_radius (a v : Point m) (hv : ∀ i, |v i| ≤ 1 / 2) :
    |∑ i, a i * v i| ≤ radius a := by
  calc
    _ ≤ ∑ i, |a i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |a i| * (1 / 2) := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold radius; ring

theorem mass_full (a : Point m) : mass a (radius a) 0 = 1 := by
  have he : band a (radius a) 0 = Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2) := by
    ext v
    constructor
    · intro hv; exact ⟨fun i => (abs_le.mp (hv.1 i)).1, fun i => (abs_le.mp (hv.1 i)).2⟩
    · intro hv
      have hb (i) : |v i| ≤ 1 / 2 := abs_le.mpr ⟨hv.1 i, hv.2 i⟩
      refine ⟨hb, ?_⟩
      rw [zero_sub, abs_neg]
      exact abs_sum_le_radius a v hb
  rw [mass, he, measureReal_def, Real.volume_Icc_pi]
  norm_num

private theorem exists_scaled_height {a : Point (m + 1)} (ha : a ≠ 0) :
    ∃ (σ : ℝ) (q : UnitCube (m + 1)), 0 < σ ∧ q.center = 0 ∧
      ∀ i, a i = σ * q.heightRow 0 i := by
  let v := WithLp.toLp 2 a
  let σ := ‖v‖
  have hv : v ≠ 0 := fun h => ha (congrArg WithLp.ofLp h)
  have hσ : 0 < σ := norm_pos_iff.mpr hv
  let e := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  let n := σ⁻¹ • v
  have hn : ‖e‖ = ‖n‖ := by simp [e, n, norm_smul, σ, hv]
  let R := (ℝ ∙ (e-n))ᗮ.reflection
  let q : UnitCube (m + 1) := ⟨0, R.symm⟩
  refine ⟨σ, q, hσ, rfl, fun i => ?_⟩
  have he : R e = n := Submodule.reflection_sub hn
  have hh : q.heightRow 0 i = σ⁻¹ * a i := congrArg (fun u : Euclidean (m+1) => u.ofLp i) he
  rw [hh, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]

/-- A nonzero linear form on a unit cube has an even density decreasing on
the positive ray. Its normalization follows by taking a band containing the support. -/
theorem exists_density {a : Point m} (ha : a ≠ 0) :
    ∃ f : ℝ → ℝ, (∀ t, 0 ≤ f t) ∧ (∀ t, f (-t) = f t) ∧ AntitoneOn f (Ici 0) ∧
      (∀ x y, IntervalIntegrable f volume x y) ∧
      (∀ x, radius a < |x| → f x = 0) ∧
      (∫ x, x^2 * f x = (∑ i, a i ^ 2) / 12) ∧
      ∀ (r s : ℝ), 0 ≤ r → mass a r s = ∫ x in (s-r)..(s+r), f x := by
  cases m with
  | zero => exact (ha (Subsingleton.elim _ _)).elim
  | succ m =>
    obtain ⟨σ, q, hσ, hc, hrow⟩ := exists_scaled_height ha
    let f := fun t : ℝ => σ⁻¹ * q.sectionArea (t / σ)
    have hlin (u : Point (m+1)) : ∑ i, a i*u i = σ * ∑ i, q.heightRow 0 i * u i := by
      simp_rw [hrow, mul_assoc, Finset.mul_sum]
    refine ⟨f, fun _ => mul_nonneg (inv_nonneg.mpr hσ.le) ENNReal.toReal_nonneg,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; simp only [f, neg_div, UnitCube.sectionArea, q.sectionDensity_neg]
    · intro x hx y hy hxy
      exact mul_le_mul_of_nonneg_left (q.antitoneOn_sectionArea (div_nonneg hx hσ.le)
        (div_nonneg hy hσ.le) (div_le_div_of_nonneg_right hxy hσ.le)) (inv_nonneg.mpr hσ.le)
    · intro x y
      have h := (q.integrable_sectionArea.intervalIntegrable (a := x/σ) (b := y/σ)).comp_mul_right
        (c := σ⁻¹)
      simpa [f, div_eq_mul_inv, hσ.ne'] using h.const_mul σ⁻¹
    · intro x hx
      have hem : q.sectionAt (q.center 0+x/σ) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        let p := Fin.cons (α := fun _ : Fin (m+1) => ℝ) (q.center 0+x/σ) w
        have hp : p ∈ q.closedTile := hw
        have hh := q.height_displacement 0 (q.coord p)
        rw [UnitCube.coord, q.frame.symm_apply_apply] at hh
        change q.center 0+x/σ-q.center 0 = ∑ i, q.heightRow 0 i * q.coord p i at hh
        apply hx.not_ge
        have h : x = ∑ i, a i * q.coord p i := by rw [hlin, ← hh]; field_simp; ring
        rw [h]; exact abs_sum_le_radius a _ (UnitCube.mem_closedTile.mp hp)
      simp [f, UnitCube.sectionArea, UnitCube.sectionDensity, hem]
    · have hs₂ : ∑ i, a i^2 = σ^2 := by
        simp_rw [hrow, mul_pow, ← Finset.mul_sum, q.sum_sq_heightRow, mul_one]
      have he (x : ℝ) : x^2 * f x = σ * ((x/σ)^2 * q.sectionArea (x/σ)) := by
        unfold f; field_simp
      simp_rw [he]
      rw [integral_const_mul, Measure.integral_comp_div (fun z => z^2 * q.sectionArea z) σ,
        abs_of_pos hσ, smul_eq_mul, q.secondMoment_sectionDensity, hs₂]
      ring
    · intro r s hr
      let S := Icc ((s-r)/σ) ((s+r)/σ)
      have hm := congrArg ENNReal.toReal (q.volume_height_mem 0 (S := S) measurableSet_Icc)
      have hi := q.volumeReal_height_mem (S := S) measurableSet_Icc
      have hs : {p : Point (m+1) | p 0 - q.center 0 ∈ S} = {p | p 0 ∈ S} := by simp [hc]
      rw [hs] at hi
      have he : band a r s = Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2) ∩
          {u | q.center 0 + ∑ i, q.heightRow 0 i * u i ∈ S} := by
        ext u
        simp only [band, mem_ofPred_eq, mem_inter_iff, mem_Icc, Pi.le_def, ← forall_and,
          abs_le, hc, Pi.zero_apply, zero_add, S, div_le_iff₀ hσ, le_div_iff₀ hσ, hlin]
        constructor <;> rintro ⟨hu, h, k⟩ <;> refine ⟨hu, ?_, ?_⟩ <;> nlinarith only [h,k]
      rw [mass, he, measureReal_def, ← hm, ← measureReal_def, hi, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) hσ.le)]
      unfold f
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _
        hσ.ne', smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]

theorem left_half_integral {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (b : ℝ) :
    ∫ x in (-b)..0, f x = ∫ x in 0..b, f x := by
  have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := b) f
  simpa only [he, neg_zero] using h.symm

private theorem primitive_lower {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hn : ∀ x, 0 ≤ f x) (hm : AntitoneOn f (Ici 0)) (hi : ∀ x y, IntervalIntegrable f volume x y)
    (htotal : ∫ x in 0..T, f x = 1 / 2) {b : ℝ} (hb : 0 ≤ b) :
    min T b / (2*T) ≤ ∫ x in 0..b, f x := by
  let z := min T b
  have hz : 0 ≤ z := le_min hT.le hb
  have hzt : z ≤ T := min_le_left ..
  have hlow := intervalIntegral.integral_mono_on hz (intervalIntegrable_const (c := f z))
    (hi 0 z) (fun x hx => hm hx.1 hz hx.2)
  have hupp := intervalIntegral.integral_mono_on hzt (hi z T) (intervalIntegrable_const (c := f z))
    (fun x hx => hm hz (hz.trans hx.1) hx.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlow hupp
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 0 z) (hi z T)
  rw [htotal] at hadd
  apply le_trans _ (intervalIntegral.integral_mono_interval (le_refl 0) hz (min_le_right T b)
    (ae_of_all _ hn) (hi 0 b))
  apply (div_le_iff₀ (show 0 < 2*T by positivity)).mpr
  change z ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hupp hz,
    mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hzt), congrArg (z * ·) hadd]

/-- On either side of zero, a centered interval up to a given point contains
at least its share of the support length. The endpoints may extend beyond the support. -/
theorem mass_lower {a : Point m} (ha : a ≠ 0) {r s : ℝ} (hs : |s| ≤ r) :
    (min (radius a) (r-s) + min (radius a) (r+s)) / (2 * radius a) ≤ mass a r s := by
  obtain ⟨f, hn, he, hm, hi, _, _, hf⟩ := exists_density ha
  have hT := radius_pos ha
  have hfull := hf (radius a) 0 hT.le
  rw [mass_full, zero_sub, zero_add, ← intervalIntegral.integral_add_adjacent_intervals
    (hi (-(radius a)) 0) (hi 0 (radius a)), left_half_integral he] at hfull
  have hh : ∫ x in 0..(radius a), f x = 1 / 2 := by linarith
  have hp : 0 ≤ r-s := by linarith [(abs_le.mp hs).2]
  have hq : 0 ≤ r+s := by linarith [(abs_le.mp hs).1]
  rw [hf r s ((abs_nonneg _).trans hs), show s-r = -(r-s) by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(r-s)) 0) (hi 0 (s+r)),
    left_half_integral he, add_comm s r, add_div]
  exact add_le_add (primitive_lower hT hn hm hi hh hp) (primitive_lower hT hn hm hi hh hq)

theorem mass_zero_coefficients {r s : ℝ} (hs : |s| ≤ r) : mass (0 : Point m) r s = 1 := by
  have he : band (0 : Point m) r s = band 0 (radius (0 : Point m)) 0 := by
    ext v
    simp [band, radius, hs]
  exact (congrArg volume.real he).trans (mass_full _)

end SquarePacking.HypercubePacking.UniformBand
