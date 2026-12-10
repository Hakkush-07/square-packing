module

public import SquarePacking.HypercubePacking.MarginalBounds
public import SquarePacking.HypercubePacking.SectionProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Near-central bands of the residual uniform sum

The second mean value theorem reduces integration against an even unimodal
density to bounds on centered intervals. This applies the uniform-interval
majorants directly to the actual marginal of a rotated unit cube.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.HypercubePacking.UniformBand

private def tailIndicator (p : ℝ) := (Ioi p).indicator (fun _ => (1 : ℝ))

private theorem mul_tailIndicator (f : ℝ → ℝ) (p : ℝ) :
    (fun x => f x * tailIndicator p x) = (Ioi p).indicator f := by
  funext x; by_cases h : x ∈ Ioi p <;> simp [h, tailIndicator]

private theorem integrable_tail {f : ℝ → ℝ} {u v : ℝ} (hi : IntervalIntegrable f volume u v)
    (p : ℝ) : IntervalIntegrable (fun x => f x * tailIndicator p x) volume u v := by
  rw [mul_tailIndicator, intervalIntegrable_iff]
  exact hi.def'.integrable.indicator measurableSet_Ioi

private theorem integral_tail (f : ℝ → ℝ) {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) :
    ∫ x in 0..b, f x * tailIndicator p x = ∫ x in (min p b)..b, f x := by
  rw [mul_tailIndicator, intervalIntegral.integral_of_le hb, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, intervalIntegral.integral_of_le (min_le_right ..)]
  apply congrArg (fun S : Set ℝ => ∫ x in S, f x)
  ext x
  simp only [mem_inter_iff, mem_Ioi, mem_Ioc, min_lt_iff]
  constructor
  · rintro ⟨h, _, hx⟩; exact ⟨Or.inl h, hx⟩
  · rintro ⟨h|h,hx⟩
    · exact ⟨h,hp.trans_lt h,hx⟩
    · exact (h.not_ge hx).elim

private theorem primitive_tail {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) :
    ∫ x in 0..b, tailIndicator p x = max (b-p) 0 := by
  have h := integral_tail (fun _ => (1:ℝ)) hp hb
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  rw [h]
  rcases le_total p b with hp | hp
  · rw [min_eq_left hp, max_eq_left (sub_nonneg.mpr hp)]
  · rw [min_eq_right hp, max_eq_right (sub_nonpos.mpr hp), sub_self]

private theorem tail_lengths {a p b : ℝ} (hp : 0 ≤ p) (hpq : p ≤ a - p) :
    max (b-p) 0 + max (b-(a - p)) 0 = 2*b*SectionProfile.outsideFraction a p b := by
  unfold SectionProfile.outsideFraction
  split_ifs with h h'
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr (h.trans hpq))]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (sub_nonpos.mpr h')]
    field_simp [show b ≠ 0 by linarith]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp [show b ≠ 0 by linarith]; ring

private theorem even_moment_half {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hi : ∀ x y, IntervalIntegrable f volume x y) (he : ∀ x, f (-x) = f x)
    (hs : ∀ x, B < |x| → f x = 0) :
    2 * (∫ x in 0..B, x^2 * f x) = ∫ x, x^2 * f x := by
  let g := fun x : ℝ => x^2 * f x
  have hg (x y : ℝ) : IntervalIntegrable g volume x y :=
    (hi x y).continuousOn_mul (continuous_id.pow 2).continuousOn
  have heg (x : ℝ) : g (-x) = g x := by simp [g,he]
  have hcut : (∫ x in Icc (-B) B, g x) = ∫ x, g x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hh : B < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    simp [g, hs x hh]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hg (-B) 0) (hg 0 B),
    left_half_integral heg] at hcut
  exact (two_mul _).trans hcut

/-- A quadratic majorant for the excluded fraction on every centered interval
also bounds the excluded probability for the actual residual sum. -/
private theorem outside_mass_le {m : ℕ} {v : Point m} (hv : v ≠ 0) {a p C D : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ a - p)
    (major : ∀ b : ℝ, 0 ≤ b → SectionProfile.outsideFraction a p b ≤ C + D*b^2) :
    1 - mass v (a/2) (a/2-p) ≤ C + D * (∑ i, v i ^ 2) / 4 := by
  obtain ⟨f,hn,he,hm,hi,hs,h₂,hf⟩ := exists_density hv
  let q := a - p
  let B := max (radius v) q
  have hq : 0 ≤ q := hp.trans hpq
  have hqB : q ≤ B := le_max_right ..
  have hpB : p ≤ B := hpq.trans hqB
  have hB : 0 ≤ B := hq.trans hqB
  have stepInt (p x y : ℝ) : IntervalIntegrable (tailIndicator p) volume x y := by
    simpa using integrable_tail (f := fun _ => (1:ℝ)) intervalIntegrable_const p
  let P := fun x : ℝ => 2*C + 6*D*x^2
  let g := fun x : ℝ => tailIndicator p x + tailIndicator q x - P x
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hg (x y : ℝ) : IntervalIntegrable g volume x y :=
    ((stepInt p x y).add (stepInt q x y)).sub (hP.intervalIntegrable ..)
  have hprim (b : ℝ) (hb : 0 ≤ b) : ∫ x in 0..b, g x ≤ 0 := by
    dsimp only [g]
    rw [intervalIntegral.integral_sub ((stepInt p ..).add (stepInt q ..))
      (hP.intervalIntegrable ..),
      intervalIntegral.integral_add (stepInt p ..) (stepInt q ..), primitive_tail hp hb,
      primitive_tail hq hb, tail_lengths hp hpq]
    dsimp only [P]
    have hpow : IntervalIntegrable (fun x : ℝ => x^2) volume 0 b :=
      (continuous_id.pow 2).intervalIntegrable ..
    rw [intervalIntegral.integral_add (intervalIntegrable_const (c := 2*C)) (hpow.const_mul (6*D)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [sub_zero, smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (major b hb) hb]
  obtain ⟨z,hz,hw⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hB (hn B) (hm.mono (fun _ h => h.1)) (hg 0 B)
  have hweighted : ∫ x in 0..B, f x * g x ≤ 0 :=
    hw.trans_le (mul_nonpos_of_nonneg_of_nonpos (hn 0) (hprim z hz.1))
  have hfull : mass v B 0 = 1 := by
    apply le_antisymm (mass_le_one ..)
    rw [← mass_full v, mass, mass]
    exact measureReal_mono (fun x hx => ⟨hx.1,hx.2.trans (le_max_left ..)⟩)
      ((volume_band_le_one ..).trans_lt (by simp)).ne
  have hhalf := hf B 0 hB
  rw [hfull, zero_sub, zero_add, ← intervalIntegral.integral_add_adjacent_intervals
    (hi (-B) 0) (hi 0 B), left_half_integral he] at hhalf
  have hmom := even_moment_half hB hi he (fun x hx => hs x ((le_max_left ..).trans_lt hx))
  rw [h₂] at hmom
  have hband := hf (a/2) (a/2-p) (by linarith)
  rw [show a/2-p-a/2 = -p by ring, show a/2-p+a/2 = q by dsimp [q]; ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-p) 0) (hi 0 q),
    left_half_integral he] at hband
  have heq (x : ℝ) : f x*g x = (f x*tailIndicator p x + f x*tailIndicator q x) -
      ((2*C)*f x + (6*D)*(x^2*f x)) := by dsimp [g,P]; ring
  have hsq : IntervalIntegrable (fun x => x^2 * f x) volume 0 B :=
    (hi 0 B).continuousOn_mul (continuous_id.pow 2).continuousOn
  have htail := (integrable_tail (hi 0 B) p).add (integrable_tail (hi 0 B) q)
  have hpoly := ((hi 0 B).const_mul (2*C)).add (hsq.const_mul (6*D))
  simp_rw [heq] at hweighted
  rw [intervalIntegral.integral_sub htail hpoly, intervalIntegral.integral_add
      (integrable_tail (hi 0 B) p) (integrable_tail (hi 0 B) q),
    integral_tail f hp hB, integral_tail f hq hB, min_eq_left hpB, min_eq_left hqB,
    intervalIntegral.integral_add ((hi 0 B).const_mul _) (hsq.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hweighted
  have hpi := intervalIntegral.integral_add_adjacent_intervals (hi 0 p) (hi p B)
  have hqi := intervalIntegral.integral_add_adjacent_intervals (hi 0 q) (hi q B)
  nlinarith only [hweighted,hpi,hqi,hhalf,hband,congrArg (D * ·) hmom,congrArg (C * ·) hhalf]

/-- For a unit normal with a component at least one half, every section within
one eighth of the center has volume at least one. -/
theorem near_central_mass {m : ℕ} {v : Point m} {a s : ℝ} (ha : 1 / 2 ≤ a) (ha' : a ≤ 1)
    (hs : |s| ≤ 1 / 8) (hsq : a ^ 2 + ∑ i, v i ^ 2 = 1) : a ≤ mass v (a / 2) s := by
  have shift : mass v (a/2) |s| = mass v (a/2) s := by
    rcases le_total 0 s with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mass_neg]
  rw [← shift]
  by_cases hv : v = 0
  · rw [hv, mass_zero_coefficients (by rw [abs_abs]; linarith)]
    exact ha'
  let p := a/2-|s|
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hpq : p ≤ a - p := by dsimp [p]; linarith [abs_nonneg s]
  have hs' : a/2-p = |s| := by dsimp [p]; ring
  rcases le_total a (2/3) with h | h
  · have hp' : a/4 ≤ p := by dsimp [p]; linarith
    have major (b : ℝ) (_ : 0 ≤ b) :
        SectionProfile.outsideFraction a p b ≤ 1/4 + 1/(4*a^2)*b^2 := by
      convert SectionProfile.small_width_majorant (r := b) (by linarith : 0 < a) hp' using 1
      ring
    have hm := outside_mass_le hv hp hpq major
    rw [hs'] at hm
    have hpos : 0 < a := by linarith
    have hfinal : 1/4 + 1/(4*a^2)*(∑ i, v i^2)/4 ≤ 1-a := by
      field_simp
      nlinarith only [hsq, mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h))
        (show 0 ≤ 16*a+17/3 by linarith), h]
    linarith only [hm,hfinal]
  · have hp' : 5/24 ≤ p := by dsimp [p]; linarith
    have major (b : ℝ) (_ : 0 ≤ b) : SectionProfile.outsideFraction a p b ≤ 0 + 2*b^2 := by
      simpa using SectionProfile.large_width_majorant (r := b) h hp'
    have hm := outside_mass_le hv hp hpq major
    rw [hs'] at hm
    nlinarith only [hm,hsq,sq_nonneg (1-a)]

end SquarePacking.HypercubePacking.UniformBand
