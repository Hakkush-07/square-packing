module

public import SquarePacking.Deficiency.ShortSlope.Kernel
public import SquarePacking.Deficiency.ShortSlope.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Complex averages on the upper section

The trace can take any values in the closed unit disk off the tile
chords. In particular a phase cutoff may vanish there. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

def moment (w : ℝ → ℝ) (Z : ℝ → ℂ) : ℂ := ∫ z, (w z : ℂ) * Z z

def average (w : ℝ → ℝ) (M : ℝ) (Z : ℝ → ℂ) := moment w Z / M

/-- The two averages in W2, with the minus sign from translating the kernel. -/
def slope (w : ℝ → ℝ) (M : ℝ) (Z : ℝ → ℂ) :=
  project (average w M Z) (average (fun z => -deriv w z) M Z)

variable {w : ℝ → ℝ} {D M L : ℝ} {Z : ℝ → ℂ}

structure Trace (Z : ℝ → ℂ) : Prop where
  meas : Measurable Z
  bound : ∀ z, ‖Z z‖ ≤ 1

private theorem mass_eq (W : Padded w D M L) : (∫ z, w z) = M :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero W.support).symm.trans W.mass

namespace Trace

variable (T : Trace Z)

include T

theorem integrable (hw : Integrable w) : Integrable (fun z => (w z : ℂ) * Z z) :=
  hw.ofReal.mul_bdd T.meas.aestronglyMeasurable (ae_of_all _ T.bound)

theorem centered (hw : Integrable w) (q : ℂ) :
    moment w (fun z => Z z - q) = moment w Z - (↑(∫ z, w z) : ℂ) * q := by
  have iq : Integrable (fun z => (w z : ℂ) * q) := hw.ofReal.mul_const q
  unfold moment
  simp_rw [mul_sub]
  rw [integral_sub (T.integrable hw) iq,
    integral_mul_const, integral_complex_ofReal]

theorem norm_mean (W : Padded w D M L) : ‖average w M Z‖ ≤ 1 := by
  rw [average, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos W.pos,
    div_le_iff₀ W.pos, one_mul]
  apply le_trans _ (mass_eq W).le
  apply norm_integral_le_of_norm_le W.int
  apply ae_of_all
  intro z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W.range z).1]
  exact mul_le_of_le_one_right (W.range z).1 (T.bound z)

theorem mean_error (W : Padded w D M L) (q : ℂ) :
    ‖average w M Z - q‖ ≤ (∫ z, w z * ‖Z z - q‖) / M := by
  have nz : (M : ℂ) ≠ 0 := by exact_mod_cast W.pos.ne'
  have eq : average w M Z - q = moment w (fun z => Z z - q) / M := by
    rw [average, T.centered W.int, mass_eq W, sub_div, mul_div_cancel_left₀ _ nz]
  rw [eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos W.pos]
  apply div_le_div_of_nonneg_right _ W.pos.le
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W.range z).1]

end Trace

end SquarePacking.Deficiency.ShortSlope
