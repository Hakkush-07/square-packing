module

public import SquarePacking.WastedSpace.SharpWaste.Charging.ChordRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The derivative of the transverse weight

The derivative oscillation on distances at most four will be of order
the inverse square of the window width. This allows a direct comparison
with a discrete difference at the nominal lower position. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

structure Kernel (w : ℝ → ℝ) (D M L N : ℝ) : Prop extends Padded w D M L where
  regular : ContDiff ℝ 1 w
  bound_deriv : ∀ z, |deriv w z| ≤ L
  change : ∀ x y, |x - y| ≤ 4 → |deriv w x - deriv w y| ≤ N

namespace Kernel

variable {w : ℝ → ℝ} {D M L N : ℝ} (W : Kernel w D M L N)

include W

theorem nn : 0 ≤ N := by simpa using W.change 0 0 (by norm_num)

theorem zero_deriv (z : ℝ) (hz : z ∉ Icc 10 (D - 10)) : deriv w z = 0 := by
  have eq : w =ᶠ[nhds z] fun _ => (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hz)
      (fun x hx => W.zero x hx)
  rw [eq.deriv_eq, deriv_const']

theorem int_deriv : Integrable (deriv w) := by
  have cont := W.regular.continuous_deriv le_rfl
  apply ((integrable_indicator_iff measurableSet_Icc).mpr
    (cont.integrableOn_Icc (a := 10) (b := D - 10))).congr
  apply ae_of_all
  intro z
  by_cases h : z ∈ Icc 10 (D - 10)
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h, W.zero_deriv z h]

theorem integral_deriv (hd : 0 ≤ D) : (∫ z, deriv w z) = 0 := by
  have supp (z) (hz : z ∉ Icc 0 D) : deriv w z = 0 :=
    W.zero_deriv z fun h => hz ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero supp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hd,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => (W.regular.differentiable_one z).hasDerivAt) (W.int_deriv.intervalIntegrable ..),
    W.zero D (fun h => by linarith [h.2]), W.zero 0 (fun h => by linarith [h.1]), sub_zero]

theorem increment {x z : ℝ} (close : |z - x| ≤ 3) :
    |-deriv w z - (w x - w (x + 1))| ≤ N := by
  obtain ⟨y, hy, d⟩ := exists_deriv_eq_slope w (show x < x + 1 by linarith)
    W.cont.continuousOn W.regular.differentiable_one.differentiableOn
  rw [add_sub_cancel_left, div_one] at d
  have h := W.change y z (abs_le.mpr (by
    constructor <;> linarith [hy.1, hy.2, abs_le.mp close]))
  rw [d] at h
  rwa [show -deriv w z - (w x - w (x + 1)) = w (x + 1) - w x - deriv w z by ring]

end Kernel

end SquarePacking.Deficiency.ShortSlope
