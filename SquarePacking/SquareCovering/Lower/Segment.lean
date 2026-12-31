module

public import SquarePacking.SquareCovering.Lower.Stripe
public import SquarePacking.SquareCovering.Lower.Energy
public import SquarePacking.Transport.SectionGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The one-sided stripe estimate on an inclined unit segment -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Stripe

def unitInterval := Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem unit_meas : MeasurableSet unitInterval := measurableSet_Icc
theorem unit_mass : volume unitInterval = 1 := by
  norm_num [unitInterval, Real.volume_Icc]

theorem unit_const (m : ℝ) : (∫ _ : ℝ in unitInterval, m) = m := by
  rw [setIntegral_const, measureReal_def, unit_mass, ENNReal.toReal_one, one_smul]

variable {r : ℝ}

/-- A polynomial majorant for the secant loss. Its quadratic
coefficient survives the weighted segment estimate. -/
def fee (a : ℝ) := (a ^ 2 + a ^ 4) / 2

theorem fee_nonneg (a : ℝ) : 0 ≤ fee a := by unfold fee; positivity

theorem fee_le {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : fee a ≤ a ^ 2 := by
  unfold fee
  linarith only [pow_le_pow_of_le_one ha.1 ha.2 (by decide : 2 ≤ 4)]

theorem fee_tile (q : UnitSquare) : fee q.inclination ≤ q.inclination ^ 2 :=
  fee_le ⟨q.inclination_nonneg, inclination_le_one q⟩

theorem projected_fee (hr : 0 < r) (h : r ≤ 1) (q : UnitSquare) (d : ℝ) :
    ∫ x in unitInterval, weight r (Real.cos q.signedAngle * x + d) ≤ 1 + fee q.inclination := by
  let b := q.inclination
  let a := Real.cos q.signedAngle
  have cos : 1 - b ^ 2 / 2 ≤ a := by
    have cmp := Real.one_sub_sq_div_two_le_cos (x := q.signedAngle)
    rwa [← sq_abs, q.abs_signedAngle] at cmp
  have sq : b ^ 2 ≤ 1 := pow_le_one₀ q.inclination_nonneg (inclination_le_one q)
  have pa : 0 < a := by linarith only [sq, cos]
  have inv : a⁻¹ ≤ 1 + fee b := by
    rw [inv_le_iff_one_le_mul₀ pa]
    unfold fee
    linarith only [mul_le_mul_of_nonneg_right cos
      (show 0 ≤ 1 + (b ^ 2 + b ^ 4) / 2 by positivity),
      mul_le_mul_of_nonneg_right sq (show 0 ≤ b ^ 4 by positivity)]
  change (∫ x in Icc (-(1 / 2 : ℝ)) (1 / 2), weight r (a * x + d)) ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_mul_add _ pa.ne', smul_eq_mul]
  exact (mul_le_of_le_one_right (by positivity) (segment hr h (by linarith only [pa])
    (by linarith only [show a ≤ 1 from Real.cos_le_one _]))).trans inv

theorem projected (hr : 0 < r) (h : r ≤ 1) (q : UnitSquare) (d : ℝ) :
    ∫ x in unitInterval, weight r (Real.cos q.signedAngle * x + d) ≤ 1 + q.inclination ^ 2 := by
  exact (projected_fee hr h q d).trans (by linarith only [fee_tile q])

/-- Freeze the weight at its minimum. The positive part of `w - 1` is
bounded by `(1 - r) w`, giving a factor of the distance to the next
integer without the diverging factor `1 / r`. -/
theorem weighted_segment_fee (hr : 0 < r) (h : r ≤ 1) (q : UnitSquare) (d : ℝ)
    {u : ℝ → ℝ} (cu : Continuous u) (pu : ∀ x, 0 ≤ u x) {b : ℝ} (pb : 0 ≤ b)
    (osc : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, u x - u y ≤ b) :
    (∫ x in unitInterval, weight r (Real.cos q.signedAngle * x + d) * u x) ≤
      (1 + fee q.inclination) * (∫ x in unitInterval, u x) + 2 * (1 - r) * b := by
  let w x := weight r (Real.cos q.signedAngle * x + d)
  have mw : Measurable w := (measurable r).comp (by fun_prop)
  have iw : IntegrableOn w unitInterval :=
    IntegrableOn.of_bound (by simp [unit_mass]) mw.aestronglyMeasurable r⁻¹
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ w x from (range hr _).1)]
        exact (range hr _).2)
  have iu : IntegrableOn u unitInterval := cu.continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨y, hy, low⟩ := (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).exists_isMinOn
    (nonempty_Icc.mpr (by norm_num)) cu.continuousOn
  let m := u y
  have bd := sub_nonneg.mpr h
  have min_le : m ≤ ∫ x in unitInterval, u x := by
    rw [← unit_const m]
    exact setIntegral_mono_on (integrableOn_const (by simp [unit_mass])) iu unit_meas
      fun _ hx => low hx
  let A := m + (1 - r) * b
  have pA : 0 ≤ A := add_nonneg (pu _) (mul_nonneg bd pb)
  have cmp (x) (hx : x ∈ unitInterval) : w x * u x ≤ A * w x + (u x - m) := by
    have wn : 0 ≤ w x := (range hr _).1
    have up : r * w x ≤ 1 := (mul_le_mul_of_nonneg_left (range hr _).2 hr.le).trans_eq
      (mul_inv_cancel₀ hr.ne')
    unfold A
    linarith only [mul_le_mul_of_nonneg_right up (sub_nonneg.mpr (show m ≤ u x from low hx)),
      mul_le_mul_of_nonneg_left (osc x hx y hy) (mul_nonneg bd wn), show m = u y from rfl]
  have im : IntegrableOn (fun _ => m) unitInterval := integrableOn_const (by simp [unit_mass])
  have cost := integral_mono_of_nonneg (μ := volume.restrict unitInterval)
    (f := fun x => w x * u x) (ae_of_all _ fun x => mul_nonneg (range hr _).1 (pu x))
    ((iw.const_mul A).add (iu.sub im)) ((ae_restrict_mem unit_meas).mono cmp)
  simp only [Pi.add_apply, Pi.sub_apply] at cost
  rw [integral_add (g := fun a => u a - m) (iw.const_mul A) (iu.sub im), integral_const_mul,
    integral_sub iu im, unit_const] at cost
  have pw : (∫ x in unitInterval, w x) ≤ 1 + fee q.inclination := projected_fee hr h q d
  have bill := mul_le_mul_of_nonneg_left pw pA
  have small : fee q.inclination ≤ 1 :=
    (fee_tile q).trans (pow_le_one₀ q.inclination_nonneg (inclination_le_one q))
  unfold A at cost bill
  change (∫ x in unitInterval, w x * u x) ≤ _
  linarith only [cost, bill, mul_le_mul_of_nonneg_right small (mul_nonneg bd pb),
    mul_le_mul_of_nonneg_left min_le (fee_nonneg q.inclination)]

theorem weighted_segment (hr : 0 < r) (h : r ≤ 1) (q : UnitSquare) (d : ℝ)
    {u : ℝ → ℝ} (cu : Continuous u) (pu : ∀ x, 0 ≤ u x) {b : ℝ} (pb : 0 ≤ b)
    (osc : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, u x - u y ≤ b) :
    (∫ x in unitInterval, weight r (Real.cos q.signedAngle * x + d) * u x) ≤
      (1 + q.inclination ^ 2) * (∫ x in unitInterval, u x) + 2 * (1 - r) * b := by
  exact (weighted_segment_fee hr h q d cu pu pb osc).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith only [fee_tile q])
      (integral_nonneg pu)) _)

end Stripe

end SquarePacking.SquareCovering
