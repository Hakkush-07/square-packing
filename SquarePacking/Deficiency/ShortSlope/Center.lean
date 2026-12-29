module

public import SquarePacking.Deficiency.ShortSlope.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the constant phase in the derivative integral

The derivative of the weight has zero integral. Centering the trace
therefore leaves the moment unchanged even at zeros of the mean. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging
open scoped ComplexConjugate

variable {w : ℝ → ℝ} {D M L N : ℝ} {Z : ℝ → ℂ}

private theorem project_integral (c : ℂ) (hi : Integrable (fun z => (w z : ℂ) * Z z)) :
    project c (moment w Z) = ∫ z, w z * project c (Z z) := by
  have h : (∫ z, (conj c * ((w z : ℂ) * Z z)).im) =
      (conj c * moment w Z).im := by
    unfold moment
    rw [← integral_const_mul]
    exact integral_im (hi.const_mul _)
  unfold project
  rw [← h, ← integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem center (W : Kernel w D M L N) (hd : 0 ≤ D) (T : Trace Z) (q : ℂ) :
    M * slope w M Z =
      ∫ z, -deriv w z * project (average w M Z) (Z z - q) := by
  let v := fun z => -deriv w z
  have iv : Integrable v := W.int_deriv.neg
  have iz : Integrable (fun z => (v z : ℂ) * (Z z - q)) := by
    simp_rw [mul_sub]
    exact (T.integrable iv).sub (iv.ofReal.mul_const q)
  have same : moment v (fun z => Z z - q) = moment v Z := by
    rw [T.centered iv]
    simp [v, integral_neg, W.integral_deriv hd]
  rw [← project_integral (average w M Z) (Z := fun z => Z z - q) iz, same]
  change M * project (average w M Z) (moment v Z / M) = _
  unfold project
  rw [← mul_div_assoc, ← mul_div_assoc, Complex.div_ofReal_im]
  have nz := W.pos.ne'
  field_simp

end SquarePacking.Deficiency.ShortSlope
