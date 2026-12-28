module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical cost of all fixed-length flights
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval

variable {v : Point → ℝ} {s h u : ℝ} (F : TransverseFlow v s)

variable {ν : Measure ℝ} [SFinite ν] {g : Point → ℝ≥0∞}

/-- Integrate an arbitrary physical cost along all starting times,
in entering coordinates. Time can carry a singular measure. -/
def flightBill (ν : Measure ℝ) (g : Point → ℝ≥0∞) (h : ℝ) (z : Point) :=
  sweep ν (fun t => ENNReal.ofReal (F.jacobian t z.2) * g (F.position t z.2,t)) h z.1

theorem bill_measurable (hv : ContDiff ℝ 1 v) (mg : Measurable g) (h : ℝ) :
    Measurable (flightBill F ν g h) := by
  let A := {p : Point × ℝ | p.2 ∈ uIcc p.1.1 (p.1.1 + h)}
  let k := fun p : Point × ℝ => (p.2,p.1.2)
  have m : MeasurableSet A :=
    (measurableSet_le (measurable_fst.fst.min (measurable_fst.fst.add_const h))
      measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.fst.max (measurable_fst.fst.add_const h)))
  have mk : Measurable k := measurable_snd.prodMk measurable_fst.snd
  have w : Measurable (fun p : Point × ℝ =>
      ENNReal.ofReal (F.jacobian p.2 p.1.2) * g (F.position p.2 p.1.2,p.2)) :=
    ((F.continuous_jacobian hv).measurable.comp mk).ennreal_ofReal.mul
      (mg.comp ((F.continuous_position.measurable.comp mk).prodMk measurable_snd))
  have ma : Measurable (Function.uncurry (fun z : Point =>
      (uIcc z.1 (z.1 + h)).indicator (fun t =>
        ENNReal.ofReal (F.jacobian t z.2) * g (F.position t z.2,t)))) := w.indicator m
  unfold flightBill sweep
  simpa only [lintegral_indicator measurableSet_uIcc] using ma.lintegral_prod_right (ν := ν)

theorem bill_integral (hv : ContDiff ℝ 1 v) (mg : Measurable g) (h : ℝ) :
    (∫⁻ z, flightBill F ν g h z) =
      ENNReal.ofReal |h| * ∫⁻ t, ∫⁻ x, g (x,t) ∂volume ∂ν := by
  let f := fun b t => ENNReal.ofReal (F.jacobian t b) * g (F.position t b,t)
  have m : Measurable (Function.uncurry f) :=
    ((F.continuous_jacobian hv).measurable.comp measurable_swap).ennreal_ofReal.mul
      (mg.comp ((F.continuous_position.measurable.comp measurable_swap).prodMk measurable_snd))
  have mb (b : ℝ) : Measurable (f b) := m.comp (measurable_const.prodMk measurable_id')
  rw [Measure.volume_eq_prod,lintegral_prod_symm _ (bill_measurable F hv mg h).aemeasurable]
  change (∫⁻ b, ∫⁻ t, sweep ν (f b) h t) = _
  simp_rw [sweep_integral (mb _)]
  rw [lintegral_const_mul _ (m.lintegral_prod_right (ν := ν)),
    lintegral_lintegral_swap m.aemeasurable]
  congr 1
  apply lintegral_congr
  intro t
  exact F.lintegral_section hv t (fun x => g (x,t))

/-- The smallest Jacobian converts an unweighted time toll to a
physical one throughout the segment, even if the toll has atoms. -/
theorem flight_payment (hv : ContDiff ℝ 1 v) (mg : Measurable g)
    {b : Point → ℝ≥0∞} (le : ∀ z : Point,
      b z ≤ ∫⁻ t in uIcc z.1 (z.1 + h), g (F.position t z.2,t) ∂ν) :
    (∫⁻ z, b z ∂flightMeasure F h) ≤
      ENNReal.ofReal |h| * ∫⁻ t, ∫⁻ x, g (x,t) ∂volume ∂ν := by
  apply (lintegral_withDensity_le_lintegral_mul volume (weight_measurable F hv h) b).trans
  apply le_trans _ (bill_integral F hv mg h).le
  apply lintegral_mono
  intro z
  apply (mul_le_mul_right (le z) (flightWeight F h z)).trans
  have m : Measurable (fun t => g (F.position t z.2,t)) :=
    mg.comp ((F.continuous_trajectory z.2).measurable.prodMk measurable_id')
  rw [← lintegral_const_mul _ m]
  apply setLIntegral_mono' measurableSet_uIcc
  exact fun t ht => mul_le_mul_left (weight_le_at F ht) _

end SquarePacking.WastedSpace.SharpWaste.Gap
