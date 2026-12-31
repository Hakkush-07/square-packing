module

public import SquarePacking.SquareCovering.Rigidity.Current.Axis
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The background phase and its derivative at the walls -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

open Fourier

variable {d : TransportDirection} {m : ℕ} {L A : ℝ}

def wave (p : Point) := gridPhase p.2
def targetWave (L : ℝ) := (rect L L).indicator wave

theorem wave_continuous : Continuous wave := continuous_gridPhase.comp continuous_snd

theorem wave_norm (p : Point) : ‖wave p‖ = 1 := norm_gridPhase _

theorem wave_deriv (x y : ℝ) : HasDerivAt (fun u => wave (x, u)) (frequency 1 * wave (x, y)) y := by
  rw [mul_comm]
  exact hasDerivAt_gridPhase (hasDerivAt_id' y)

theorem frequency_norm : ‖frequency 1‖ = 2 * Real.pi := by
  rw [frequency, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, mul_one,
    Real.norm_of_nonneg (by positivity)]

theorem wall_inside {p : Point} (h : p ∈ rect L L) : wall L p = wave p := by
  rw [wall, indicator_of_mem h.1, max_eq_right h.2.1, min_eq_right h.2.2]
  rfl

private theorem wall_line (hl : 0 ≤ L) (x y : ℝ) (e : y ∉ ({0, L} : Set ℝ)) :
    HasDerivAt (fun u => wall L (x, u)) (frequency 1 * targetWave L (x, y)) y := by
  by_cases hx : x ∈ Icc 0 L
  · simp only [mem_insert_iff, mem_singleton_iff, not_or] at e
    rcases lt_or_gt_of_ne e.1 with hy | hy
    · rw [targetWave, indicator_of_notMem (show (x, y) ∉ rect L L from
        fun h => hy.not_ge h.2.1), mul_zero]
      apply (hasDerivAt_const y (gridPhase 0)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hy] with u hu
      rw [wall, indicator_of_mem hx, max_eq_left (le_of_lt hu), min_eq_right hl]
    rcases lt_or_gt_of_ne e.2 with h | h
    · rw [targetWave, indicator_of_mem (show (x, y) ∈ rect L L from ⟨hx, hy.le, h.le⟩)]
      apply (wave_deriv x y).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hy, gt_mem_nhds h] with u a b
      exact wall_inside ⟨hx, le_of_lt a, le_of_lt b⟩
    rw [targetWave, indicator_of_notMem (show (x, y) ∉ rect L L from
      fun e => h.not_ge e.2.2), mul_zero]
    apply (hasDerivAt_const y (gridPhase L)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with u hu
    rw [wall, indicator_of_mem hx, min_eq_left ((le_of_lt hu).trans (le_max_right ..))]
  rw [targetWave, indicator_of_notMem (show (x, y) ∉ rect L L from fun e => hx e.1), mul_zero]
  simpa only [wall, indicator_of_notMem hx] using hasDerivAt_const y (0 : ℂ)

theorem act_mul (k : Point → ℝ) (a : ℂ) (F : Point → ℂ) (z : Point) :
    act k (fun p => a * F p) z = a * act k F z := by
  rw [act, act, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by simp only [mul_smul_comm]

theorem wall_deriv (hl : 0 ≤ L) (hm : 0 < (m : ℝ)) (hg : Tap (gradient d m (0, 1)) m A)
    (z : Point) : act (gradient d m (0, 1)) (wall L) z =
      frequency 1 * act (profile d m) (targetWave L) z := by
  rw [← act_mul]
  have mt : Measurable (targetWave L) :=
    wave_continuous.measurable.indicator (measurableSet_Icc.prod measurableSet_Icc)
  apply axis_deriv (s := {0, L}) (by simp) hm hg (wall_measurable _) (wall_bound _)
    (measurable_const.mul mt) (C := ‖frequency 1‖) _ _ (wall_line hl)
  · intro p
    change ‖frequency 1 * targetWave L p‖ ≤ _
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    by_cases e : p ∈ rect L L <;> simp [targetWave, e, wave_norm]
  · intro x
    by_cases h : x ∈ Icc (0 : ℝ) L
    · simp only [wall, indicator_of_mem h]
      exact continuous_gridPhase.comp (by fun_prop)
    simp only [wall, indicator_of_notMem h]
    exact continuous_const

theorem wave_zero (d : TransportDirection) (hm : 0 < (m : ℝ)) (z : Point) :
    act (gradient d m (1, 0)) wave z = 0 := by
  have e := hasDerivAt_first (smooth_regular d hm wave_continuous.locallyIntegrable
    |>.differentiable one_ne_zero) z.1 z.2
  have eq : (fun x => smooth d m wave (x, z.2)) = fun _ => smooth d m wave z := by
    funext x
    simp only [smooth_eq, act, wave, Prod.snd_sub]
  rw [eq] at e
  have a := e.unique (hasDerivAt_const _ _)
  rw [directional, smooth_deriv d hm wave_continuous.locallyIntegrable] at a
  exact a

theorem wave_small (hm : 0 < (m : ℝ)) (hg : Tap (gradient d m (0, 1)) m A) (z : Point) :
    ‖act (profile d m) wave z‖ ≤ A := by
  have e := axis_deriv (s := ∅) countable_empty hm hg wave_continuous.measurable
    (fun p => (wave_norm p).le) (D := fun p => frequency 1 * wave p)
    (measurable_const.mul wave_continuous.measurable)
    (fun p => show ‖frequency 1 * wave p‖ ≤ ‖frequency 1‖ by rw [norm_mul, wave_norm, mul_one])
    (fun x => continuous_gridPhase) (fun x y _ => wave_deriv x y) z
  have b := hg.act_le (fun p => (wave_norm p).le) zero_le_one z
  rw [e, act_mul, norm_mul, frequency_norm, mul_one] at b
  exact (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three] :
    (1 : ℝ) ≤ 2 * Real.pi)).trans b

end Current

end Rigidity

end SquarePacking.SquareCovering
