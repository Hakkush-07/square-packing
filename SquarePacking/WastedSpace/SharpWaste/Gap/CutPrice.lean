module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PathPrice
public import SquarePacking.WastedSpace.SharpWaste.Gap.CutTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging signed drops at the arrival endpoint
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval

variable {v g : Point → ℝ} {s C : ℝ} (G : TransverseFlow v s)

/-- Price of all starts in one half-plane. -/
def totalPrice (g : Point → ℝ) (y : ℝ) (right : Bool) (h : ℝ) :=
  ∫⁻ z, price G g y right h z

def absChange (g : Point → ℝ) (h : ℝ) (z : Point) :=
  ENNReal.ofReal |g (arrival G h z) - g (arrival G 0 z)|

def flightTax {v : Point → ℝ} (C h : ℝ) :=
  ENNReal.ofReal C * (ENNReal.ofReal |h| * ∫⁻ t, lineFlux v t)

theorem landed (h u : ℝ) (z : Point) :
    land G h (arrival G u z) = arrival G (u+h) z := by
  simp only [land,arrival,move,G.label_position,add_assoc]

theorem cut_switch {y : ℝ} {right : Bool} {a b : Point}
    (hit : a ∈ half y right) (miss : b ∉ half y right) :
    |a.1 - y| ≤ |b.1 - a.1| := by
  cases right
  · change a.1 ≤ y at hit
    change ¬ b.1 ≤ y at miss
    rw [abs_of_nonpos (by linarith : a.1 - y ≤ 0)]
    linarith [le_abs_self (b.1-a.1)]
  change y < a.1 at hit
  change ¬ y < b.1 at miss
  rw [abs_of_nonneg (by linarith : 0 ≤ a.1 - y)]
  linarith [neg_le_abs (b.1-a.1)]

theorem zone_bill (hv : ContDiff ℝ 1 v) (C h y : ℝ) :
    ENNReal.ofReal C * flightMeasure G h (arrival G 0 ⁻¹' cutZone v h y) ≤
      2 * flightTax (v := v) C h := by
  have m := cutZone_measurable hv h y
  have area : flightMeasure G h (arrival G 0 ⁻¹' cutZone v h y) ≤ volume (cutZone v h y) := by
    rw [← Measure.map_apply (arrival_continuous G 0).measurable m]
    exact flight_marginal G hv left_mem_uIcc _
  exact (mul_le_mul_right (area.trans (cutZone_area hv h y)) _).trans_eq
    (mul_left_comm _ _ _)

/-- Convert positive drops to half of the absolute change, with the
arrival in the chosen half-plane. All exit costs are line fluxes. -/
theorem price_target (hv : ContDiff ℝ 1 v)
    (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    (mg : Measurable g) (nn : ∀ z, 0 ≤ g z) (cap : ∀ z, g z ≤ C)
    (fin : (∫⁻ z, ENNReal.ofReal (g z)) ≠ ∞) (y : ℝ) (right : Bool) (h : ℝ) :
    2 * totalPrice G g y right (-h) ≤
      (∫⁻ z in arrival G h ⁻¹' half y right, absChange G g h z ∂flightMeasure G h) +
      5 * flightTax (v := v) C h := by
  let A := half y right
  let X := arrival G 0 ⁻¹' A
  let Y := arrival G h ⁻¹' A
  let m := flightMeasure G h
  let T := flightTax (v := v) C h
  have ma : MeasurableSet A := half_measurable ..
  have my : MeasurableSet Y := ma.preimage (arrival_continuous G h).measurable
  have mx : MeasurableSet X := ma.preimage (arrival_continuous G 0).measurable
  have out : (∫⁻ z in X \ Y, ENNReal.ofReal (g (arrival G 0 z)) ∂m) ≤ 2 * T := by
    have sub : X \ Y ⊆ arrival G 0 ⁻¹' cutZone v h y :=
      fun z hz => cutZone_travel G hv speed z (cut_switch (right := right) hz.1 hz.2)
    apply (setLIntegral_mono' (mx.diff my)
      (g := fun _ => ENNReal.ofReal C) (fun z _ => ENNReal.ofReal_le_ofReal (cap _))).trans
    rw [setLIntegral_const]
    exact (mul_le_mul_right (measure_mono sub) _).trans (zone_bill G hv C h y)
  let f := price G g y right (-h)
  have mf : Measurable f := price_measurable hv mg G y right (-h)
  have bound (z) : f z ≤ ENNReal.ofReal C := by
    apply indicator_le _ z
    exact fun a _ => ENNReal.ofReal_le_ofReal ((sub_le_self _ (nn _)).trans (cap _))
  have step := (arrival_defect G hv (h := h) right_mem_uIcc mf bound).trans
    (add_le_add le_rfl (mul_le_mul_right (weight_loss G hv right_mem_uIcc) _))
  have eq : (∫⁻ z, f (arrival G h z) ∂m) =
      ∫⁻ z in Y, ENNReal.ofReal (g (arrival G h z) - g (arrival G 0 z)) ∂m := by
    rw [← lintegral_indicator my]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ Y
    · change arrival G h z ∈ half y right at hz
      rw [show f (arrival G h z) = _ from indicator_of_mem hz _,landed,add_neg_cancel,
        indicator_of_mem (show z ∈ Y from hz)]
    exact (indicator_of_notMem (show arrival G h z ∉ half y right from hz) _).trans
      (indicator_of_notMem hz _).symm
  change totalPrice G g y right (-h) ≤ (∫⁻ z, f (arrival G h z) ∂m) + T at step
  rw [eq] at step
  have signed := signed_target_finite G hv h mg nn cap ma
    (ne_top_of_le_ne_top fin (setLIntegral_le_lintegral A _))
  apply (mul_le_mul_right step 2).trans
  rw [mul_add]
  apply (add_le_add (signed.trans (add_le_add (add_le_add le_rfl out)
    (mul_le_mul_right (weight_loss G hv left_mem_uIcc) _))) le_rfl).trans_eq
  unfold absChange T flightTax
  ring

end SquarePacking.WastedSpace.SharpWaste.Gap
