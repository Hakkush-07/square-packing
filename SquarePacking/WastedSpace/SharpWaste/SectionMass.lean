module

public import SquarePacking.WastedSpace.SharpWaste.PathTilt
public import SquarePacking.WastedSpace.SharpWaste.PackingRestart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Path charges on the entire entering section

The time band can move with the start. Its total cost is bounded by
the same band of the physical density before integrating over starts.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {t₀ : ℝ}

theorem continuous_labelMass (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    {w : Point → ℝ} (cw : Continuous w) {l r : ℝ} (lr : l ≤ r) :
    Continuous (labelMass F w l r) := by
  let W := fun p : Point => w (F.position p.1 p.2, p.1) * F.jacobian p.1 p.2
  have h : Continuous W := (cw.comp (F.continuous_position.prodMk continuous_fst)).mul
    (F.continuous_jacobian hv)
  have eq : labelMass F w l r = fun y => ∫ u in l..r, W (u, y) := by
    ext y
    rw [intervalIntegral.integral_of_le lr, ← integral_Icc_eq_integral_Ioc]
    rfl
  rw [eq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun y u => W (u, y)) (h.comp continuous_swap) continuous_const

theorem section_mass (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    {w : Point → ℝ} (cw : Continuous w) (nw : ∀ p, 0 ≤ w p) (iw : Integrable w)
    {l r : ℝ} (lr : l ≤ r) :
    Integrable (labelMass F w l r) ∧ (∫ y, labelMass F w l r y) =
      ∫ p in {p : Point | p.2 ∈ Icc l r}, w p := by
  let W := fun z => ENNReal.ofReal (w z)
  let s := {p : Point | p.2 ∈ Icc l r}
  have ms : MeasurableSet s := measurableSet_Icc.preimage measurable_snd
  have eq : (fun y => ENNReal.ofReal (labelMass F w l r y)) = F.weightedCost (s.indicator W) := by
    ext y
    have cf : Continuous (fun u => w (F.position u y, u) * F.jacobian u y) :=
      (cw.comp ((F.continuous_trajectory y).prodMk continuous_id')).mul
        ((F.continuous_jacobian hv).comp (continuous_id'.prodMk continuous_const))
    rw [labelMass, ofReal_integral_eq_lintegral_ofReal cf.integrableOn_Icc
      (ae_of_all _ fun u => mul_nonneg (nw _) (F.jacobian_pos u y).le),
      ← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ Icc l r
    · rw [indicator_of_mem hu, indicator_of_mem
        (show (F.position u y, u) ∈ s from hu), mul_comm,
        ENNReal.ofReal_mul (F.jacobian_pos _ _).le]
    rw [indicator_of_notMem hu, indicator_of_notMem
      (show (F.position u y, u) ∉ s from hu), mul_zero]
  have mass : (∫⁻ y, ENNReal.ofReal (labelMass F w l r y)) = ENNReal.ofReal (∫ p in s, w p) := by
    rw [eq, F.lintegral_weightedCost hv (cw.measurable.ennreal_ofReal.indicator ms),
      lintegral_indicator ms, ofReal_integral_eq_lintegral_ofReal iw.integrableOn (ae_of_all _ nw)]
  have nn := labelMass_nonneg F nw l r
  have ii : Integrable (labelMass F w l r) := by
    refine ⟨(continuous_labelMass F hv cw lr).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (nn _), mass,
      ENNReal.ofReal_lt_top]
  refine ⟨ii, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ nn)] at mass
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg nn) (integral_nonneg nw)).mp mass

end SquarePacking.WastedSpace.SharpWaste
