module

public import SquarePacking.SquareCovering.Sharp.WindowDrift
public import SquarePacking.WastedSpace.SharpWaste.HalfStarts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Starting a band of trajectories from a low-tilt row -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K e : ℝ}

/-- In angle units the cost has only one inverse power of the scale.
It controls every starting point, with the same cap and center. -/
theorem slab_start (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (he : 0 < e) (se : e ≤ 1) :
    ∃ D : Point → ℝ, Integrable D ∧ (∀ p, 0 ≤ D p) ∧
      (∫ p, D p) ≤ (112 * K + 160 * kernelVariation * K) * (diskArea 12).toReal *
        (n - L ^ 2 : ℝ) / e ∧
      ∀ p, D p ≤ e → ∀ {T : ℝ}, ‖vector t L δ p‖ ≤ T * e →
        ∀ y ∈ rowSpan p.1 (1 / e), ‖vector t L δ (y, p.2)‖ ≤ (T + 1) * e ∧
          |speed t L δ (y, p.2)| ≤ (4 * T + 1) * e := by
  let w := density t L 12
  have cw : Continuous w := continuous_density ..
  let m := rowMass w (1 / e)
  let A := kernelVariation * K
  have na := mul_nonneg variation_nonneg hk
  obtain ⟨iw, mass⟩ := density_integral c hl 12
  obtain ⟨im, total⟩ := row_mass cw.measurable iw (one_div_pos.mpr he)
  have nw (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  have nm (p) : 0 ≤ m p := integral_nonneg fun _ => ENNReal.toReal_nonneg
  let D := fun p => 112 * K * w p + 80 * A * m p
  have nd (p) : 0 ≤ D p := add_nonneg (mul_nonneg (by positivity) (nw p))
    (mul_nonneg (by unfold A; positivity) (nm p))
  refine ⟨D, (iw.const_mul _).add (im.const_mul _), nd, ?_, ?_⟩
  · unfold D m w A
    unfold w at total im
    rw [integral_add (iw.const_mul _) (im.const_mul _), integral_const_mul, integral_const_mul,
      total, mass]
    have ne : 0 ≤ (n : ℝ) - L ^ 2 := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right se
      (by positivity : 0 ≤ K * (diskArea 12).toReal * ((n : ℝ) - L ^ 2))]
  intro p low T band y hy
  have row {g : UnitSquare → ℝ} {B C : ℝ} (bd : ∀ q, |g q| ≤ B)
      (grad : ∀ p, ‖fderiv ℝ (average t L g) p‖ ≤ kernelVariation * (C * (K * w p))) :
      |average t L g (y, p.2) - average t L g p| ≤ 2 * (C * A) * m p := by
    have cf : ContDiff ℝ 1 (average t L g) := (average_regular t L bd).of_le (by simp)
    exact row_variation cf cw (fun z => (grad z).trans_eq (by unfold A; ring))
      (one_div_pos.mpr he) hy
  have x := row (C := 9) (abs_signedCap_le hp.le) fun z => (gradients c hl h hp hs z).1
  have j := row (C := 9) (cross_bound hp hs) fun z => (gradients c hl h hp hs z).2.1
  have a := row (C := 40) (abs_slopeWeight_le hp) fun z => (gradients c hl h hp hs z).2.2
  have diff := (norm_sub_norm_le (vector t L δ (y, p.2)) (vector t L δ p)).trans
    ((Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add x j))
  unfold D at low
  constructor
  · linarith only [band, diff, low, mul_nonneg na (nm p), mul_nonneg hk (nw p)]
  change |speed t L δ (y, p.2) - speed t L δ p| ≤ _ at a
  have u : |speed t L δ p| ≤ 4 * ‖vector t L δ p‖ + 112 * (K * w p) :=
    speed_le c hl h hp hs p
  linarith only [u, abs_sub_abs_le_abs_sub (speed t L δ (y, p.2)) (speed t L δ p), a, low, band]

end SquarePacking.SquareCovering.Sharp
