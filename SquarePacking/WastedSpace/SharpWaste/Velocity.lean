module

public import SquarePacking.WastedSpace.SharpWaste.VectorField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tapered velocity with the same spatial kernel as the tilt

The slope agrees with the tangent up to δ/2 and decreases linearly
to zero at δ. Clipping the signed coordinate before evaluating the
tangent gives a Lipschitz bound independent of δ.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def slopeFactor (δ : ℝ) (q : UnitSquare) : ℝ :=
  min 1 (max 0 (2 - 2 * q.inclination / δ))

def slopeWeight (δ : ℝ) (q : UnitSquare) : ℝ :=
  signedSlope (orientation (signedCap (δ / 2) q)) * slopeFactor δ q

def capVelocity {ι : Type*} (tile : ι → UnitSquare) (δ : ℝ) : Point → ℝ :=
  smoothComponent tile (slopeWeight δ)

theorem slopeWeight_eq {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    {q : UnitSquare} (h : q.inclination ≤ δ / 2) :
    slopeWeight δ q = Real.tan q.signedAngle := by
  have stop : 1 ≤ 2 - 2 * q.inclination / δ := by
    have := (div_le_one hp).mpr (by linarith : 2 * q.inclination ≤ δ)
    linarith
  rw [slopeWeight, signedCap_eq (by linarith) h, signedSlope_eq_tan (by
    rw [q.abs_signedAngle, slopeCutoffAngle]; linarith), slopeFactor,
    min_eq_left (stop.trans (le_max_right ..)), mul_one]

theorem slopeWeight_zero {δ : ℝ} (hp : 0 < δ) {q : UnitSquare} (h : δ ≤ q.inclination) :
    slopeWeight δ q = 0 := by
  have stop : 2 ≤ 2 * q.inclination / δ := (le_div_iff₀ hp).mpr (by linarith)
  simp [slopeWeight, slopeFactor, max_eq_left (sub_nonpos.mpr stop)]

private theorem abs_slope_part {δ : ℝ} (hp : 0 < δ) (q : UnitSquare) :
    |signedSlope (orientation (signedCap (δ / 2) q))| ≤ 2 * δ := by
  have h := abs_signedSlope_sub_le (signedCap (δ / 2) q) 0
  rw [signedSlope_eq_tan (x := 0) (by simpa using slopeCutoffAngle_pos.le),
    Real.tan_zero, sub_zero] at h
  have cmp := orientationDist_le_abs_sub (signedCap (δ / 2) q) 0
  rw [sub_zero] at cmp
  linarith only [cmp, h, abs_signedCap_le (half_pos hp).le q]

theorem slopeFactor_mem (δ : ℝ) (q : UnitSquare) : slopeFactor δ q ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

theorem abs_slopeWeight_le {δ : ℝ} (hp : 0 < δ) (q : UnitSquare) :
    |slopeWeight δ q| ≤ 2 * δ := by
  rw [slopeWeight, abs_mul, abs_of_nonneg (slopeFactor_mem δ q).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (slopeFactor_mem δ q).2).trans (abs_slope_part hp q)

theorem slopeWeight_le_cap {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (q : UnitSquare) :
    |slopeWeight δ q| ≤ 4 * min q.inclination δ := by
  rcases le_total q.inclination (δ / 2) with h | h
  · rw [min_eq_left (by linarith : q.inclination ≤ δ), slopeWeight, abs_mul,
      abs_of_nonneg (slopeFactor_mem δ q).1, signedCap_eq (by linarith) h,
      q.orientation_signedAngle]
    exact (mul_le_of_le_one_right (abs_nonneg _) (slopeFactor_mem δ q).2).trans
      (abs_signedSlope_le_inclination q)
  · exact (abs_slopeWeight_le hp q).trans (by
      linarith [le_min h (show δ / 2 ≤ δ by linarith)])

theorem slopeWeight_lipschitz {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (q r : UnitSquare) :
    |slopeWeight δ q - slopeWeight δ r| ≤ 40 * orientationDist q.angle r.angle := by
  let D := orientationDist q.angle r.angle
  have f : |slopeFactor δ q - slopeFactor δ r| ≤ 2 * D / δ := by
    have h := abs_inclination_sub_le q r
    have nn : 0 ≤ 2 * D / δ :=
      div_nonneg (mul_nonneg (by norm_num) ((abs_nonneg _).trans h)) hp.le
    apply (abs_min_sub_min_le_max ..).trans
    refine max_le (by simpa using nn)
      ((abs_max_sub_max_le_max ..).trans (max_le (by simpa using nn) ?_))
    rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, ← mul_sub, abs_div, abs_mul,
      abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (by unfold D; linarith) hp.le
  let v := fun a => signedSlope (orientation (signedCap (δ / 2) a))
  have diff : |v q - v r| ≤ 36 * D := by
    apply (abs_signedSlope_sub_le ..).trans
    have step := (orientationDist_le_abs_sub ..).trans
      (cap_components_le (half_pos hp) (by linarith) q r).1
    unfold D
    linarith
  have eq : slopeWeight δ q - slopeWeight δ r =
      (v q - v r) * slopeFactor δ q + v r * (slopeFactor δ q - slopeFactor δ r) := by
    unfold slopeWeight v
    ring
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (slopeFactor_mem δ q).1]
  apply (add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (slopeFactor_mem δ q).2).trans diff)
    (mul_le_mul (abs_slope_part hp r) f (abs_nonneg _) (by positivity))).trans_eq
  change 36 * D + 2 * δ * (2 * D / δ) = 40 * D
  field_simp
  ring

end SquarePacking.WastedSpace.SharpWaste
