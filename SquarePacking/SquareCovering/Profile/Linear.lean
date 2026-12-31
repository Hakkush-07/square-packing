module

public import SquarePacking.SquareCovering.Profile.Background
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An affine current test on each full tile -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


variable {L s : ℝ}

private def affine (L : ℝ) (p : Point) : ℂ := ↑(p.2 - L)

private theorem affine_reg (L) : ContDiff ℝ 1 (affine L) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_snd.sub contDiff_const)

private theorem affine_eq (q : UnitSquare) (L : ℝ) (p : Point) :
    line L p.2 + integrand q (affine L) p =
    value q 1 p - frequency 1 * ((1 - ↑(Real.cos q.angle)) * Rigidity.Current.jump q p) *
      ↑(p.2 - L) := by
  have e : fderiv ℝ (affine L) p (secondAxis q.angle) = ↑(Real.cos q.angle) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const L)
    change fderiv ℝ (Complex.ofRealCLM ∘ fun x : Point =>
        (ContinuousLinearMap.snd ℝ ℝ ℝ) x - L) p _ = _
    rw [h.fderiv]
    rfl
  rw [integrand, e]
  simp only [line, value, source, affine, one_mul]
  ring

private theorem cos_error (y : ℝ) : |1 - Real.cos y| ≤ |y| ^ 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one y)), sq_abs]
  have h := Real.cos_two_mul (y/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  have e := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := y/2)) 2
  rw [sq_abs, sq_abs] at e
  linarith only [e, h, Real.sin_sq_add_cos_sq (y/2), sq_nonneg y]

private theorem local_error (q : UnitSquare) {p : Point} (hp : p ∈ q.closedTile)
    (h : |p.2 - L| ≤ 3 * L) :
    background L p + (integrand q (affine L) p).re ≤
    (gridPhase (q.center.2 - 1/2)).re + 10 * |q.angle| + 48 * L * |q.angle| ^ 2 := by
  have w := center_error q hp (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have b : ‖frequency 1 * ((1 - ↑(Real.cos q.angle)) * Rigidity.Current.jump q p) *
      ↑(p.2 - L)‖ ≤ 48 * L * |q.angle| ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, frequency_norm, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have u := mul_le_mul (cos_error q.angle) (jump_le q p) (norm_nonneg _) (sq_nonneg _)
    have v := mul_le_mul (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four]) u
      (by positivity) (by norm_num)
    exact (mul_le_mul v h (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have e := (abs_le.mp ((Complex.abs_re_le_norm _).trans b)).1
  have d := (abs_le.mp ((Complex.abs_re_le_norm _).trans w)).2
  rw [background, ← Complex.add_re, affine_eq, Complex.sub_re]
  rw [Complex.sub_re] at d
  linarith only [d, e, mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg q.angle)]

theorem tile_range (hl : 1 ≤ L) {q : UnitSquare} {z : Point}
    (hz : z ∈ rect L L) (inside : z ∈ q.closedTile) {p : Point} (hp : p ∈ q.closedTile) :
    |p.2 - L| ≤ 3 * L := by
  have b (x : Point) (h : x ∈ q.closedTile) : |x.2 - q.center.2| ≤ 1 := by
    have d := Metric.mem_ball.mp (q.closedTile_subset_disk h)
    rw [dist_eq_norm] at d
    exact (Complex.abs_im_le_norm _).trans d.le
  rw [abs_le]
  constructor <;> linarith only [hl, (abs_le.mp (b z inside)).1, (abs_le.mp (b z inside)).2,
    (abs_le.mp (b p hp)).1, (abs_le.mp (b p hp)).2, hz.2.1, hz.2.2]

theorem tile_background (hs : 0 < s) (one : s ≤ 1)
    (d : TransportDirection) (q : UnitSquare)
    (bd : ∀ p ∈ (d.sectionTile q).closedTile, |p.2 - L| ≤ 3 * L) :
    let x := q.inclination
    let w := ramp s x
    loss d q + w * (∫ p in (d.sectionTile q).closedTile, background L p) ≤
      1 + 11 / s * x + 48 * L * (w * x ^ 2) := by
  intro x w
  let T := d.sectionTile q
  have u : IntegrableOn (background L) T.closedTile :=
    (bg_cont L).continuousOn.integrableOn_compact T.isCompact_closedTile
  have v : IntegrableOn (integrand T (affine L)) T.closedTile :=
    (continuous_integrand T (affine_reg L)).continuousOn.integrableOn_compact T.isCompact_closedTile
  have i : IntegrableOn (fun p => (integrand T (affine L) p).re) T.closedTile := v.re
  have e := setIntegral_mono_on (u.add i)
    (integrableOn_const (C := (gridPhase (T.center.2 - 1/2)).re + 10 * |T.angle| +
      48 * L * |T.angle| ^ 2) (by simp)) T.isClosed_closedTile.measurableSet
    (fun p hp => local_error T hp (bd p hp))
  have z : (∫ p in T.closedTile, (integrand T (affine L) p).re) = 0 :=
    (integral_re v).trans (by rw [full_tile T (affine_reg L)]; rfl)
  simp only [Pi.add_apply, integral_add u i, z, add_zero, setIntegral_const, measureReal_def,
    UnitSquare.volume_closedTile, ENNReal.toReal_one, one_smul] at e
  have eq : |T.angle| = x := d.abs_sectionTile_angle q
  rw [eq] at e
  have xn : 0 ≤ x := q.inclination_nonneg
  have wr : w ∈ Icc (0 : ℝ) 1 := ramp_range hs _
  have err : 1 - w ≤ 1/s * x := by
    have r := ramp_lip hs x 0
    rw [ramp_low hs.le hs, sub_zero, abs_of_nonneg xn, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr wr.2)] at r
    exact r
  have pp : |(gridPhase (T.center.2 - 1/2)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (norm_gridPhase _).le
  have xx : x ≤ 1/s * x := le_mul_of_one_le_left xn ((le_div_iff₀ hs).mpr (by simpa using one))
  unfold loss phase
  rw [show (11 : ℝ) / s = 11 * (1/s) by ring]
  linarith only [mul_le_mul_of_nonneg_left e wr.1,
    mul_le_mul_of_nonneg_left (abs_le.mp pp).1 (sub_nonneg.mpr wr.2),
    mul_le_of_le_one_left xn wr.2, err, xx]

end SquarePacking.SquareCovering.Profile
