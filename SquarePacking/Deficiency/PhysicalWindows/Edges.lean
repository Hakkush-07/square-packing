module

public import SquarePacking.Deficiency.PhysicalWindows.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint strips of interlaced offset families -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}

def part (Q : Tube tile δ) (u v : ℝ) : Tube tile δ := { Q with l := u, r := v }

theorem stripe_le (Q : Tube tile δ) (t : ℝ) :
    bill (stripeWaste Q) t ≤ ∫ y in Icc (Q.F.position t Q.a) (Q.F.position t Q.b),
      windowDensity tile (Q.d.physical (y, t)) := by
  let a := Q.F.position t Q.a
  let b := Q.F.position t Q.b
  let f := fun y => windowDensity tile (Q.d.physical (y, t))
  let g := fun y => wasteAt tile (Q.d.physical (y, t))
  have cf : Continuous f := (continuous_hole_charge _ 200).comp
    (Q.d.physical.continuous.comp (continuous_id'.prodMk continuous_const))
  have cg : Continuous g := (continuous_hole_charge _ 10).comp
    (Q.d.physical.continuous.comp (continuous_id'.prodMk continuous_const))
  have eq : bill (stripeWaste Q) t = ∫ y in Icc a b, g y := by
    rw [integral_Icc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change stripeWaste Q (y, t) = (Ioo a b).indicator g y
      by_cases h : y ∈ Ioo a b
      · have inside : (y, t) ∈ stripe Q := h
        rw [stripeWaste, indicator_of_mem inside, indicator_of_mem h]
        rfl
      have out : (y, t) ∉ stripe Q := h
      rw [stripeWaste, indicator_of_notMem out, indicator_of_notMem h]
  rw [eq]
  exact setIntegral_mono_on cg.integrableOn_Icc cf.integrableOn_Icc measurableSet_Icc
    fun y _ => wasteAt_le_windowDensity ..

theorem part_cost (Q : Tube tile δ) (ab : Q.a ≤ Q.b) (ig : Integrable (wasteAt tile))
    {u v : ℝ} (time : u ≤ v) :
    (∫ t in Icc u v, bill (stripeWaste Q) t) ≤ (part Q u v).budget := by
  have iw := (bill_int (stripeWaste_integrable Q ig)).1
  have cw : Continuous (windowDensity tile ∘ Q.d.physical) :=
    (continuous_hole_charge _ 200).comp Q.d.physical.continuous
  have cf := continuous_swept Q.F cw ab
  simp only [part, Tube.budget, Restart.swept, intervalIntegral.integral_of_le time,
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_on iw.integrableOn cf.integrableOn_Icc measurableSet_Icc
    fun t _ => stripe_le Q t

def front (Q : Tube tile δ) := part Q Q.l (Q.l + 2)
def back (Q : Tube tile δ) := part Q (Q.r - 3) Q.r

theorem front_time (Q : Tube tile δ) : (front Q).l ≤ (front Q).r := by
  change Q.l ≤ Q.l + 2
  linarith

theorem back_time (Q : Tube tile δ) : (back Q).l ≤ (back Q).r := by
  change Q.r - 3 ≤ Q.r
  linarith

theorem sum_edges {n : ℕ} {L Z : ℝ} {P : Packing (Fin n) L L} {β : Type} [Fintype β]
    {S : β → Tube P.pinwheelCompletion δ} (hl : 0 ≤ L) (pz : 0 < Z)
    (ab : ∀ i, (S i).a ≤ (S i).b)
    (first : Parallel fun i => front (S i)) (last : Parallel fun i => back (S i)) :
    (∑ i, edgeCost (S i) Z) ≤ ENNReal.ofReal (2 * Z * densityFactor * P.waste) := by
  have ig := (integral_wasteAt _ ((P.volume_pinwheelCompletion_uncovered hl).trans_ne
    ENNReal.ofReal_ne_top)).1
  have a := sum_costs hl first fun i => front_time (S i)
  have b := sum_costs hl last fun i => back_time (S i)
  calc
    _ ≤ ∑ i, ENNReal.ofReal (Z * ((front (S i)).budget + (back (S i)).budget)) := by
      refine Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) pz.le)
      · exact part_cost _ (ab i) ig (front_time _)
      exact part_cost _ (ab i) ig (back_time _)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg pz.le
        (add_nonneg (budget_nn _ (front_time _)) (budget_nn _ (back_time _)))),
        ← Finset.mul_sum, Finset.sum_add_distrib]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (add_le_add a b) pz.le).trans_eq
        (by ring))

end SquarePacking.Deficiency.PhysicalWindows
