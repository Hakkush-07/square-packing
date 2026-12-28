module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Windows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Delay forces a definite decrease on regular expansions
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- Times and positions have been divided by w. Two opposite quarters
of a window of length δ force a delay on a moving front. -/
theorem entry_delay {δ L η x u v s t : ℝ}
    (first : u ≤ x + δ / 4) (last : x + 3 * δ / 4 ≤ v)
    (speed : v - u ≤ t - s + η) (err : η ≤ δ / 6)
    (start : 0 ≤ s) (stop : t ≤ 2 * L) (small : L ≤ 1 / 16) :
    δ / 3 ≤ t - s ∧ t - s ≤ 1 / 2 := by
  constructor <;> linarith

theorem phase_chord {u : ℝ} (l : 0 ≤ u) (h : u ≤ 1 / 2) :
    4 * u ≤ ‖gridPhase u - 1‖ := by
  have lo := Real.mul_le_sin (mul_nonneg Real.pi_pos.le l)
    (show Real.pi * u ≤ Real.pi / 2 by linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
  rw [show 2 / Real.pi * (Real.pi * u) = 2 * u by field_simp] at lo
  rw [gridPhase,Circle.coe_exp,mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),show 2 * Real.pi * u / 2 = Real.pi * u by ring]
  linarith [le_abs_self (Real.sin (Real.pi * u))]

/-- A common correction does not affect the comparison. Here a and b
are the two initial unit phases. The second term on the right is the
distance of their predicted final phases. -/
theorem initial_cost {a b : ℂ} (ha : ‖a‖ = 1) {δ u v : ℝ} (pd : 0 ≤ δ)
    (lo : δ / 3 ≤ u - v) (hi : u - v ≤ 1 / 2) :
    4 * δ / 3 ≤ ‖a - b‖ + ‖a * gridPhase u - b * gridPhase v‖ := by
  have h := phase_chord (show 0 ≤ u - v by linarith) hi
  have eq : ‖a * gridPhase u - a * gridPhase v‖ = ‖gridPhase (u - v) - 1‖ := by
    rw [← mul_sub,norm_mul,ha,one_mul,show gridPhase u - gridPhase v =
      (gridPhase (u - v) - 1) * gridPhase v by rw [sub_mul,one_mul,← gridPhase_add,
        sub_add_cancel],norm_mul,norm_gridPhase,mul_one]
  have triangle := norm_sub_le (a * gridPhase u - b * gridPhase v)
    (a * gridPhase v - b * gridPhase v)
  rw [sub_sub_sub_cancel_right,eq,← sub_mul,norm_mul,norm_gridPhase] at triangle
  linarith

/-- The good set can consist of just one of the two orders of opposite
quarters. The cost survives averaging and then clipping. -/
theorem clip_cost {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Set α) (ms : MeasurableSet S) (fin : μ S ≠ ⊤) (mass : 1 / 16 ≤ μ.real S)
    {δ : ℝ} (pd : 0 ≤ δ) (d e : α → ℝ) (id : Integrable d μ) (ie : Integrable e μ)
    (nd : ∀ z, 0 ≤ d z) (ne : ∀ z, 0 ≤ e z)
    (delay : ∀ z ∈ S, 4 * δ / 3 ≤ d z + e z) :
    δ / 12 ≤ min δ (∫ z, d z ∂μ) + ∫ z, e z ∂μ := by
  have h : (∫ z, S.indicator (fun _ => 4 * δ / 3) z ∂μ) ≤ ∫ z, d z + e z ∂μ := by
    apply integral_mono ((integrable_indicator_iff ms).mpr (integrableOn_const fin)) (id.add ie)
    intro z
    change S.indicator (fun _ => 4 * δ / 3) z ≤ d z + e z
    by_cases hz : z ∈ S
    · simpa only [indicator_of_mem hz] using delay z hz
    simpa only [indicator_of_notMem hz] using add_nonneg (nd z) (ne z)
  rw [integral_indicator ms,setIntegral_const,smul_eq_mul,integral_add id ie] at h
  rcases min_choice δ (∫ z, d z ∂μ) with u | u
  · rw [u]
    linarith [integral_nonneg (f := e) (μ := μ) (fun z => ne z)]
  rw [u]
  nlinarith

end SquarePacking.WastedSpace.SharpWaste.Gap
