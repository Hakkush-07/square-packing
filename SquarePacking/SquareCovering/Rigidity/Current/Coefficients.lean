module

public import SquarePacking.SquareCovering.Rigidity.Current.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clipped slopes and rotation rates in section coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

variable {n m : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {d : TransportDirection}

def radius (m : ℕ) := (2 * √(m : ℝ))⁻¹

def slope (m : ℕ) (d : TransportDirection) (a : ℝ) :=
  max (-radius m) (min (radius m) (d.sign * signedSlope (orientation a)))

def rate (b : ℝ) := √(1 + b ^ 2) - 1

def angle (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) (p : Point) :=
  ownerAngle t L (d.physical p)

def velocity (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (d : TransportDirection) :=
  slope m d ∘ angle t L d

def drift (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (d : TransportDirection) :=
  smooth d m (velocity t L m d)

def rotation (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (d : TransportDirection) (p : Point) :=
  2 * Real.pi * rate (velocity t L m d p)

theorem radius_nonneg (m : ℕ) : 0 ≤ radius m := by unfold radius; positivity

theorem slope_bound (m : ℕ) (d : TransportDirection) (a : ℝ) :
    |slope m d a| ≤ radius m :=
  abs_le.mpr ⟨le_max_left .., max_le (neg_le_self (radius_nonneg m)) (min_le_left ..)⟩

private theorem clip_le (a b r : ℝ) :
    |max (-r) (min r a) - max (-r) (min r b)| ≤ |a - b| := by
  have e := abs_le.mp (le_refl |a - b|)
  rw [abs_le]
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith [e.1, e.2, abs_nonneg (a - b)]

theorem slope_lip (m : ℕ) (d : TransportDirection) (a b : ℝ) :
    |slope m d a - slope m d b| ≤ 4 * orientationDist a b := by
  apply (clip_le ..).trans
  rw [← mul_sub, abs_mul, show |d.sign| = 1 by cases d <;> simp [TransportDirection.sign],
    one_mul]
  exact abs_signedSlope_sub_le a b

theorem slope_zero (m : ℕ) (d : TransportDirection) : slope m d 0 = 0 := by
  simp [slope, signedSlope_eq_tan (x := 0) (by simpa using slopeCutoffAngle_pos.le),
    min_eq_right (radius_nonneg m), max_eq_right (neg_nonpos.mpr (radius_nonneg m))]

theorem rate_nonneg (b : ℝ) : 0 ≤ rate b :=
  sub_nonneg.mpr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg b)))

theorem rate_sq (b : ℝ) : rate b ≤ b ^ 2 := by
  unfold rate
  nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + b ^ 2 by positivity),
    sq_nonneg (√(1 + b ^ 2) - 1)]

theorem rate_lip {a b r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) :
    |rate a - rate b| ≤ r * |a - b| := by
  have sq (x : ℝ) : (rate x + 1) ^ 2 = 1 + x ^ 2 := by
    rw [rate, sub_add_cancel, Real.sq_sqrt (by positivity)]
  have k : (rate a - rate b) * (rate a + rate b + 2) = (a - b) * (a + b) := by
    linarith only [sq a, sq b]
  have eq := congrArg abs k
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ rate a + rate b + 2 by
    linarith [rate_nonneg a, rate_nonneg b])] at eq
  have u := mul_le_mul_of_nonneg_left ((abs_add_le a b).trans (add_le_add ha hb))
    (abs_nonneg (a - b))
  linarith only [eq, u, mul_nonneg (abs_nonneg (rate a - rate b))
    (add_nonneg (rate_nonneg a) (rate_nonneg b))]

theorem slope_active (d : TransportDirection) (hm : 4 ≤ (m : ℝ)) (q : UnitSquare)
    (e : mask m q ≠ 0) : slope m d q.angle = -Real.tan (d.sectionTile q).angle := by
  have mp : 0 < (m : ℝ) := by linarith only [hm]
  have a : 8 * √(m : ℝ) * q.inclination < 1 := by
    by_contra! h
    exact e (max_eq_left (sub_nonpos.mpr h))
  have b : |d.sign * signedSlope (orientation q.angle)| ≤ radius m := by
    rw [abs_mul, show |d.sign| = 1 by cases d <;> simp [TransportDirection.sign], one_mul]
    apply (abs_signedSlope_le_inclination q).trans
    rw [radius, ← one_div, le_div_iff₀ (by positivity)]
    linarith only [a]
  have small : |q.signedAngle| ≤ slopeCutoffAngle := by
    rw [q.abs_signedAngle, slopeCutoffAngle]
    have one := Real.one_le_sqrt.mpr (by linarith only [hm] : 1 ≤ (m : ℝ))
    linarith only [a, Real.pi_gt_three, mul_le_mul_of_nonneg_right one q.inclination_nonneg]
  rw [slope, min_eq_right (abs_le.mp b).2, max_eq_right (abs_le.mp b).1,
    ← q.orientation_signedAngle, signedSlope_eq_tan small]
  cases d <;> simp [TransportDirection.sign, TransportDirection.sectionTile,
    UnitSquare.canonical, UnitSquare.swapAxes]

theorem rate_active (d : TransportDirection) (hm : 4 ≤ (m : ℝ)) (q : UnitSquare)
    (e : mask m q ≠ 0) :
    rate (slope m d q.angle) * Real.cos (d.sectionTile q).angle =
      1 - Real.cos (d.sectionTile q).angle := by
  let a := (d.sectionTile q).angle
  have ha : |a| ≤ Real.pi / 4 := (d.abs_sectionTile_angle _).le.trans q.inclination_le
  have hp : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo (abs_lt.mp
    (ha.trans_lt (by linarith [Real.pi_pos])))
  have eq : 1 + (-Real.tan a) ^ 2 = (Real.cos a)⁻¹ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    linarith only [Real.sin_sq_add_cos_sq a]
  rw [slope_active d hm q e, rate]
  change (√(1 + (-Real.tan a) ^ 2) - 1) * Real.cos a = 1 - Real.cos a
  rw [eq, Real.sqrt_sq (by positivity), sub_mul, inv_mul_cancel₀ hp.ne', one_mul]

theorem angle_measurable (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) :
    Measurable (angle t L d) := by
  have h : Measurable (ownerAngle t L) :=
    Finset.measurable_sum _ fun i _ => measurable_const.indicator (measurable_owned ..)
  exact h.comp d.physical.continuous.measurable

theorem velocity_measurable (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ)
    (d : TransportDirection) : Measurable (velocity t L m d) := by
  have h : LipschitzWith 4 (slope m d) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq]
    apply (slope_lip m d a b).trans
    norm_num
    exact orientationDist_le_abs_sub a b
  exact h.continuous.measurable.comp (angle_measurable ..)

theorem drift_regular (t : Fin n → UnitSquare) (L : ℝ) (hm : 0 < (m : ℝ))
    (d : TransportDirection) : ContDiff ℝ 1 (drift t L m d) :=
  smooth_regular d hm (local_of_bound (velocity_measurable ..) fun p => by
    rw [Real.norm_eq_abs]
    exact slope_bound m d _)

end Current

end Rigidity

end SquarePacking.SquareCovering
