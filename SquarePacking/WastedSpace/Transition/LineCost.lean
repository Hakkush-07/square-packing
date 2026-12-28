module

public import SquarePacking.WastedSpace.Transition.Wrapped
import Mathlib.Tactic.Linarith

/-! # Phase speed on the unwrapped part of the board -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

def lineCost (d : TransportDirection) (f : Point → ℝ) (J : ℝ → ℝ) (L : ℝ) (z : Point) :=
  (unwrapped J L ×ˢ Icc 0 L).indicator (fun p => ENNReal.ofReal (f (d.physical p)))
    (d.physical.symm z)

theorem lineCost_measurable (d : TransportDirection) {f : Point → ℝ} (hf : Continuous f)
    {J : ℝ → ℝ} (hj : Continuous J) (L : ℝ) : Measurable (lineCost d f J L) :=
  (((hf.comp d.physical.continuous).measurable.ennreal_ofReal).indicator
    ((measurable_unwrapped hj L).prod measurableSet_Icc)).comp d.physical.symm.continuous.measurable

/-- A small integrated defect pays for every inside-board secant
on the unwrapped sections. The missing incoming segment costs nothing
because the phase speed is nonnegative. -/
theorem lineCost_le (d : TransportDirection) {f : Point → ℝ} (hf : Continuous f)
    (nn : ∀ z, 0 ≤ f z) {s L r B : ℝ} (hs : s ≤ 0) (hl : 0 ≤ L) (hr : r ≤ 1 / 4)
    (hj : Continuous (sectionLoss (fun z => -f (d.physical z)) s L))
    (loss : (∫⁻ x in Icc 0 L, defect r (sectionLoss (fun z => -f (d.physical z)) s L x)) ≤
      ENNReal.ofReal B) :
    let J := sectionLoss (fun z => -f (d.physical z)) s L
    (∫⁻ z, lineCost d f J L z) ≤ 2 * ENNReal.ofReal B := by
  intro J
  have m := measurable_unwrapped hj L
  rw [← d.lintegral_physical]
  simp only [lineCost, LinearIsometryEquiv.symm_apply_apply]
  rw [lintegral_indicator (m.prod measurableSet_Icc), Measure.volume_eq_prod,
    setLIntegral_prod (fun z => ENNReal.ofReal (f (d.physical z)))
      (hf.comp d.physical.continuous).measurable.ennreal_ofReal.aemeasurable]
  have cmp : (∫⁻ x in unwrapped J L, 2 * defect r (J x)) ≤ 2 * ENNReal.ofReal B := by
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact mul_le_mul_right ((lintegral_mono_set (show unwrapped J L ⊆ Icc 0 L from
      fun _ h => h.1)).trans loss) _
  apply le_trans _ cmp
  refine setLIntegral_mono' m (fun x hx => le_trans ?_ (unwrapped_loss hr hx.2))
  apply (lintegral_mono_set (Icc_subset_Icc hs (le_refl L))).trans
  have cf : Continuous (fun t => f (d.physical (x,t))) :=
    (hf.comp d.physical.continuous).comp (continuous_const.prodMk continuous_id)
  have eq : J x = ∫ t in Icc s L, f (d.physical (x,t)) := by
    dsimp only [J, sectionLoss]
    rw [intervalIntegral.integral_of_le (hs.trans hl), integral_neg, neg_neg,
      integral_Icc_eq_integral_Ioc]
  rw [eq, ofReal_integral_eq_lintegral_ofReal cf.integrableOn_Icc (ae_of_all _ (fun _ => nn _))]

end SquarePacking.WastedSpace.Transition
