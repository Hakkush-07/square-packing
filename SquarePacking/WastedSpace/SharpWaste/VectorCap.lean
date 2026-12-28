module

public import SquarePacking.WastedSpace.SharpWaste.SignedCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Capping the angle circle

The outer arc joins the endpoints of the clipped signed angle by a
semicircle. Its length as a vector does not fall at the quarter-turn
identification. We use the Euclidean norm on the two components.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Second component, zero on the entire signed branch around zero. -/
def crossCap (δ : ℝ) (q : UnitSquare) : ℝ :=
  if q.inclination ≤ Real.pi / 8 then 0 else -(δ * Real.cos (4 * q.signedAngle))

def capVector (δ : ℝ) (q : UnitSquare) : ℂ := ⟨signedCap δ q, crossCap δ q⟩

theorem norm_capVector {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (q : UnitSquare) :
    ‖capVector δ q‖ = min q.inclination δ := by
  have hn := q.inclination_nonneg
  suffices ‖capVector δ q‖ ^ 2 = (min q.inclination δ) ^ 2 from
    (sq_eq_sq₀ (norm_nonneg _) (le_min hn hp.le)).mp this
  rw [Complex.sq_norm, Complex.normSq_apply]
  change signedCap δ q * signedCap δ q + crossCap δ q * crossCap δ q = _
  by_cases h : q.inclination ≤ δ
  · rw [signedCap_eq hs h, min_eq_left h, crossCap, ite_eq_left (h.trans hs),
      ← q.abs_signedAngle, sq_abs]
    ring
  rw [min_eq_right (le_of_not_ge h)]
  by_cases hi : q.inclination ≤ Real.pi / 8
  · rw [signedCap, crossCap, ite_eq_left hi, ite_eq_left hi]
    rw [← q.abs_signedAngle] at h
    rcases le_total 0 q.signedAngle with hq | hq
    · rw [abs_of_nonneg hq] at h
      rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith : -δ ≤ δ)]
      ring
    · rw [abs_of_nonpos hq] at h
      rw [min_eq_left (hq.trans hp.le), max_eq_left (by linarith)]
      ring
  · rw [signedCap, crossCap, ite_eq_right hi, ite_eq_right hi]
    linear_combination δ ^ 2 * Real.sin_sq_add_cos_sq (4 * q.signedAngle)

private theorem clip_le (δ x y : ℝ) :
    |max (-δ) (min x δ) - max (-δ) (min y δ)| ≤ |x - y| := by
  apply (abs_max_sub_max_le_max ..).trans
  simpa using abs_min_sub_min_le_max x δ y δ

private theorem trig_distance (q r : UnitSquare) :
    |Real.sin (4 * q.signedAngle) - Real.sin (4 * r.signedAngle)| ≤
      4 * orientationDist q.angle r.angle ∧
    |Real.cos (4 * q.signedAngle) - Real.cos (4 * r.signedAngle)| ≤
      4 * orientationDist q.angle r.angle := by
  let a := orientation q.angle - orientation r.angle
  let x := a.toReal + 4 * r.signedAngle
  have lift : (x : Real.Angle) = ((4 * q.signedAngle : ℝ) : Real.Angle) := by
    unfold x
    rw [Real.Angle.coe_add, Real.Angle.coe_toReal]
    change a + orientation r.signedAngle = orientation q.signedAngle
    unfold a
    rw [r.orientation_signedAngle, q.orientation_signedAngle, sub_add_cancel]
  have eq : ‖a‖ = |a.toReal| := by
    calc
      _ = ‖(a.toReal : Real.Angle)‖ := by rw [Real.Angle.coe_toReal]
      _ = _ := (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2 (by
        rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        linarith [a.abs_toReal_le_pi])
  have d : |x - 4 * r.signedAngle| = 4 * orientationDist q.angle r.angle := by
    unfold x orientationDist
    rw [add_sub_cancel_right, dist_eq_norm, ← eq]
    unfold a
    ring
  rw [← Real.Angle.sin_coe (4 * q.signedAngle), ← Real.Angle.cos_coe (4 * q.signedAngle),
    ← lift, Real.Angle.sin_coe, Real.Angle.cos_coe, ← d]
  exact ⟨Real.abs_sin_sub_sin_le .., Real.abs_cos_sub_cos_le ..⟩

private theorem cap_endpoint {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (q : UnitSquare)
    (h : q.inclination ≤ Real.pi / 8) :
    ∃ y, |q.signedAngle - y| = Real.pi / 8 - q.inclination ∧
      max (-δ) (min y δ) = δ * Real.sin (4 * y) ∧ Real.cos (4 * y) = 0 := by
  rw [← q.abs_signedAngle] at h ⊢
  rcases le_total 0 q.signedAngle with ht | ht
  · refine ⟨Real.pi / 8, ?_⟩
    rw [abs_of_nonneg ht] at h ⊢
    rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_right hs, max_eq_right (by linarith : -δ ≤ δ),
      show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp [neg_sub]
  · refine ⟨-(Real.pi / 8), ?_⟩
    rw [abs_of_nonpos ht] at h ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ q.signedAngle - -(Real.pi / 8)),
      min_eq_left (by linarith : -(Real.pi / 8) ≤ δ), max_eq_left (neg_le_neg hs),
      show 4 * -(Real.pi / 8) = -(Real.pi / 2) by ring, Real.sin_neg, Real.cos_neg,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp [add_comm]

private theorem scale_diff {δ x y t : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (h : |x - y| ≤ t) : |δ * x - δ * y| ≤ t := by
  rw [← mul_sub, abs_mul, abs_of_pos hp]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [Real.pi_le_four])).trans h

private theorem mixed_cap {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (q r : UnitSquare)
    (h : q.inclination ≤ Real.pi / 8) (h' : ¬ r.inclination ≤ Real.pi / 8) :
    |signedCap δ q - signedCap δ r| ≤ 9 * orientationDist q.angle r.angle ∧
    |crossCap δ q - crossCap δ r| ≤ 9 * orientationDist q.angle r.angle := by
  obtain ⟨y, dist, eq, zero⟩ := cap_endpoint hp hs q h
  have d : |q.signedAngle - y| ≤ orientationDist q.angle r.angle := by
    rw [dist]
    linarith [(abs_le.mp (abs_inclination_sub_le q r)).1]
  have d' : |4 * y - 4 * q.signedAngle| ≤ 4 * orientationDist q.angle r.angle := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left d (by norm_num)
  obtain ⟨s, c⟩ := trig_distance q r
  have trig {f : ℝ → ℝ} (lip : ∀ x y, |f x - f y| ≤ |x - y|)
      (step : |f (4 * q.signedAngle) - f (4 * r.signedAngle)| ≤
        4 * orientationDist q.angle r.angle) :
      |δ * f (4 * y) - δ * f (4 * r.signedAngle)| ≤ 8 * orientationDist q.angle r.angle := by
    apply scale_diff hp hs
    apply (abs_sub_le _ (f (4 * q.signedAngle)) _).trans
    linarith [(lip _ _).trans d']
  simp only [signedCap, crossCap, h, h', ↓reduceIte]
  constructor
  · have hclip := (clip_le δ q.signedAngle y).trans d
    rw [eq] at hclip
    apply (abs_sub_le _ (δ * Real.sin (4 * y)) _).trans
    linarith [trig Real.abs_sin_sub_sin_le s]
  · have hc := trig Real.abs_cos_sub_cos_le c
    rw [zero, mul_zero, zero_sub, abs_neg] at hc
    rw [zero_sub, neg_neg]
    linarith [abs_nonneg (q.signedAngle - y)]

/-- A uniform constant on the whole orientation circle, including the seam. -/
theorem cap_components_le {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (q r : UnitSquare) :
    |signedCap δ q - signedCap δ r| ≤ 9 * orientationDist q.angle r.angle ∧
    |crossCap δ q - crossCap δ r| ≤ 9 * orientationDist q.angle r.angle := by
  have hn : 0 ≤ orientationDist q.angle r.angle := (abs_nonneg _).trans (abs_inclination_sub_le q r)
  by_cases h : q.inclination ≤ Real.pi / 8
  · by_cases h' : r.inclination ≤ Real.pi / 8
    · simp only [signedCap, crossCap, h, h', ↓reduceIte, sub_self, abs_zero]
      exact ⟨(clip_le ..).trans (by rw [small_angle_distance h h']; linarith), by positivity⟩
    · exact mixed_cap hp hs q r h h'
  · by_cases h' : r.inclination ≤ Real.pi / 8
    · rw [abs_sub_comm, abs_sub_comm (crossCap δ q), orientationDist, dist_comm]
      exact mixed_cap hp hs r q h' h
    · obtain ⟨s, c⟩ := trig_distance q r
      simp only [signedCap, crossCap, h, h', ↓reduceIte, neg_sub_neg]
      rw [abs_sub_comm (δ * Real.cos _)]
      exact ⟨(scale_diff hp hs s).trans (by linarith), (scale_diff hp hs c).trans (by linarith)⟩

end SquarePacking.WastedSpace.SharpWaste
