module

public import SquarePacking.SquareCovering.Sharp.RowFit
public import SquarePacking.WastedSpace.SharpWaste.ShortTraces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform control of the inclination on the short row -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e δ α τ T R : ℝ} {z : Point}


def signedTilt (t : Fin n → UnitSquare) (L δ : ℝ) (p : Point) := (vector t L δ p).re

theorem short_changes (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (he : 0 < e) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (ha : 0 < α) :
    ∃ S : Set Point, MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal
        (144 * (kernelVariation * K) * (diskArea 12).toReal / α * (n - L ^ 2 : ℝ) / e ^ 2) ∧
      ∀ z ∉ S, ∀ y ∈ rowSpan z.1 (2 * (1 / e)),
        ‖vector t L δ (y, z.2) - vector t L δ z‖ ≤ α * e := by
  let w := density t L 12
  let A := kernelVariation * K
  have na : 0 ≤ A := mul_nonneg variation_nonneg hk
  have cw : Continuous w := continuous_density ..
  have pr : 0 < 2 * (1 / e) := by positivity
  obtain ⟨iw, mass⟩ := density_integral c hl 12
  obtain ⟨ii, total⟩ := row_mass cw.measurable iw pr
  let m := rowMass w (2 * (1 / e))
  let V := {p | α * e ≤ 36 * A * m p}
  have nn (p) : 0 ≤ m p := integral_nonneg fun _ => ENNReal.toReal_nonneg
  refine ⟨toMeasurable volume V, measurableSet_toMeasurable .., ?_, ?_⟩
  · rw [measure_toMeasurable]
    apply (tail_volume (ii.const_mul (36 * A))
      (fun p => mul_nonneg (by positivity) (nn p)) (mul_pos ha he)).trans_eq
    rw [integral_const_mul, total]
    unfold w A
    rw [mass]
    congr 1
    field_simp
    ring
  intro z out y hy
  have low : 36 * A * m z ≤ α * e :=
    le_of_not_ge fun h => out (subset_toMeasurable volume V h)
  have row {g : UnitSquare → ℝ} {B : ℝ} (bd : ∀ q, |g q| ≤ B)
      (grad : ∀ p, ‖fderiv ℝ (average t L g) p‖ ≤ kernelVariation * (9 * (K * w p))) :
      |average t L g (y, z.2) - average t L g z| ≤ 2 * (9 * A) * m z :=
    row_variation ((average_regular t L bd).of_le (by simp)) cw
      (fun p => (grad p).trans_eq (by unfold A; ring)) pr hy
  have u := row (abs_signedCap_le hp.le) fun p => (gradients c hl h hp hs p).1
  have v := row (cross_bound hp hs) fun p => (gradients c hl h hp hs p).2.1
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add u v).trans (by linarith only [low]))

theorem GoodCenter.short_angle (g : GoodCenter t L K e α τ z)
    (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (h : Control t L (fun p => K * density t L 12 p))
    (he : 0 < e) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (ha : 0 < α)
    (room : (T + α) * e ≤ δ / 2) (tiny : (T + α) ^ 2 * e ≤ α)
    (band : ‖vector t L δ z‖ ∈ Icc (3 * α * e) (T * e)) :
    |‖vector t L δ z‖ - abs (signedTilt t L δ z)| ≤ 2 * α * e ∧
    |signedTilt t L δ z - Real.sin (modelFrame t L z 10 e).angle| ≤ 2 * α * e := by
  obtain ⟨j, hj, _⟩ := c.label hl z
  let q := complete t L j
  let β := (modelFrame t L z 10 e).angle
  have pay : 18 * (K * density t L 12 z) ≤ α * e / 2 := by
    apply le_trans _ g.point
    unfold boxCost
    linarith only [mul_nonneg variation_nonneg (h.nonneg z)]
  have cmp := (magnitude_error c hl h hp hs (incident_near hj)).trans pay
  obtain ⟨_, up, half, inc⟩ := cap_band ha he hs room q band.1 band.2 cmp
  have lim : q.inclination ≤ δ := by linarith
  rw [min_eq_left lim] at cmp
  have err : |signedTilt t L δ z - q.signedAngle| ≤ α * e / 2 := by
    rw [← signedCap_eq hs lim]
    exact (Complex.abs_re_le_norm (vector t L δ z - capVector δ q)).trans
      ((vector_error c hl h hp hs (incident_near hj)).trans pay)
  have ref := g.near j hj inc
  have mag := (abs_abs_sub_abs_le_abs_sub ..).trans ref
  rw [UnitSquare.abs_signedAngle] at mag
  have top : |β| ≤ (T + α) * e := by
    change |q.inclination - abs β| ≤ _ at mag
    linarith [(abs_le.mp mag).1]
  have sin : |Real.sin β - β| ≤ α * e := by
    apply (sine_correction (by linarith [Real.pi_pos] : |β| < Real.pi / 2)).trans
    exact (pow_le_pow_left₀ (abs_nonneg _) top 2).trans (by
      rw [mul_pow, sq e, ← mul_assoc]; exact mul_le_mul_of_nonneg_right tiny he.le)
  constructor
  · have d := (abs_abs_sub_abs_le_abs_sub ..).trans err
    rw [UnitSquare.abs_signedAngle, abs_sub_comm] at d
    exact (abs_sub_le _ q.inclination _).trans ((add_le_add cmp d).trans
      (by linarith [mul_pos ha he]))
  rw [abs_sub_comm] at sin
  have a : |signedTilt t L δ z - β| ≤ α * e :=
    (abs_sub_le _ q.signedAngle _).trans ((add_le_add err ref).trans_eq (add_halves ..))
  exact (abs_sub_le _ β _).trans ((add_le_add a sin).trans_eq (by ring))

end SquarePacking.SquareCovering.Sharp
