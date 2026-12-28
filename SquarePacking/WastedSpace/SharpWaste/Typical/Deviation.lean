module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total energy discrepancy from a single block
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter

/-- No measurability of the final summand is needed. -/
theorem collect {μ : Measure ℝ} {f g : ℝ → ℝ} {a A B : ℝ}
    (ma : Measurable f) (na : 0 ≤ a) (nA : 0 ≤ A) (nB : 0 ≤ B)
    (u : (∫⁻ t, ENNReal.ofReal (f t) ∂μ) ≤ ENNReal.ofReal A)
    (w : (∫⁻ t, ENNReal.ofReal (g t) ∂μ) ≤ ENNReal.ofReal B) :
    (∫⁻ t, ENNReal.ofReal (a * f t + g t) ∂μ) ≤ ENNReal.ofReal (a * A + B) := by
  refine le_trans (b := ∫⁻ t, ENNReal.ofReal a * ENNReal.ofReal (f t) +
      ENNReal.ofReal (g t) ∂μ) (lintegral_mono fun t => ?_) ?_
  · rw [← ENNReal.ofReal_mul na]
    exact ENNReal.ofReal_add_le ..
  have m : Measurable (fun t => ENNReal.ofReal a * ENNReal.ofReal (f t)) :=
    measurable_const.mul ma.ennreal_ofReal
  rw [lintegral_add_left m,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_add (mul_nonneg na nA) nB,ENNReal.ofReal_mul na]
  exact add_le_add (mul_le_mul_of_nonneg_left u zero_le) w

variable {f g α p : ℝ → ℝ} {x a u T η τ v r c : ℝ}

theorem Section.energy (h : Section f g α x a u T η τ v) :
    traceEnergy f = traceEnergy g := by
  unfold traceEnergy
  simp_rw [h.signed,sq_abs]

/-- The energy of the trace and that of the actual tiles both follow
the same block. The bound controls the full integrals on the line. -/
theorem Section.total_error (h : Section f g α x a u T η τ v)
    (pa : 0 < a) (pt : 0 < T) (pu : 0 < u) (pv : 0 < v) (ph : 0 < η)
    (pτ : 0 < τ) (hr : r < 1) (hx : 1 ≤ x)
    (tiny : 36 * u ≤ a) (room : 36 * u * (T + a) ≤ v * a ^ 2)
    (fee : (2 * penalty a T u + T + 1) * τ ≤ v)
    (main : Principal f g x c a r u v τ) :
    ∃ l s, let I := Icc l s ∩ Icc 0 (x ^ 30)
      (∫⁻ t, ENNReal.ofReal (deviation (g t) (α t) (block I (a / x ^ 12) t))) ≤
        ENNReal.ofReal (v * (2 * (1 - r) + v) + 2 * v) := by
  obtain ⟨_,upper,p,b,_,_,_,_,approx,_,cap,l,s,_,inner,outer⟩ := main
  refine ⟨l,s,?_⟩
  intro I
  let D := fun t => ENNReal.ofReal (deviation (g t) (α t) (block I (a / x ^ 12) t))
  have mz : MeasurableSet (zone x) := measurableSet_Icc
  have supp : (∫⁻ t, D t) = ∫⁻ t in zone x, D t := by
    rw [← lintegral_indicator mz]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ zone x
    · exact (indicator_of_mem ht D).symm
    have out : t ∉ Icc 0 (x ^ 30) := fun e =>
      ht ⟨by linarith only [e.1],by linarith only [e.2]⟩
    have miss : t ∉ I := fun e => out e.2
    rw [indicator_of_notMem ht]
    simp [D,deviation,h.zero t ht,h.outside t out,block,indicator_of_notMem miss]
  let C := penalty a T u
  have pc : 0 < C := penalty_pos pa pt pu
  have px := zero_lt_one.trans_le hx
  have en : 0 < 2 * (1 - r) + v := by linarith
  rw [h.energy] at upper
  have g2 : Measurable (fun t => g t ^ 2) := h.mg.pow_const 2
  have m2 : Measurable (fun t => min (g t) (η / x ^ 12) ^ 2) :=
    (h.mg.min measurable_const).pow_const 2
  have err : Measurable (fun t => |g t - α t|) := (h.mg.sub h.ma).norm
  have pay : (∫⁻ t in zone x, ENNReal.ofReal (C / x ^ 12 * |g t - p t|)) ≤
      ENNReal.ofReal (C * τ) := by
    simp_rw [ENNReal.ofReal_mul (show 0 ≤ C / x ^ 12 by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left approx zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),show C / x ^ 12 * (τ * x ^ 12) = C * τ by field_simp]
  have cost := collect err (show 0 ≤ C + T + 1 by positivity) pτ.le (by positivity)
    ((setLIntegral_le_lintegral (zone x) _).trans h.error) pay
  have low := collect m2 (show (0 : ℝ) ≤ 1 by norm_num) pv.le (by positivity)
    ((setLIntegral_le_lintegral (zone x) _).trans h.low) cost
  have bound := collect g2 pv.le en.le (by positivity)
    ((setLIntegral_le_lintegral (zone x) _).trans upper) low
  change (∫⁻ t, D t) ≤ _
  rw [supp]
  refine le_trans ?_ (bound.trans (ENNReal.ofReal_le_ofReal (by
    change (2 * C + T + 1) * τ ≤ v at fee
    linarith only [fee])))
  apply lintegral_mono
  intro t
  simp only [one_mul]
  exact ENNReal.ofReal_le_ofReal (h.pointwise pa pt pu pv ph tiny room hx cap inner outer)

end SquarePacking.WastedSpace.SharpWaste.Typical
