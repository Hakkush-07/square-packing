module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CutPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Opposite signs on either side of the cut
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open scoped Interval

variable {v g : Point → ℝ} {s C : ℝ} (G : TransverseFlow v s)

def variationAt (g : Point → ℝ) (h : ℝ) :=
  ∫⁻ z, absChange G g h z ∂flightMeasure G h

theorem change_reverse (hv : ContDiff ℝ 1 v) (mg : Measurable g) (h : ℝ) (A : Set Point)
    (ma : MeasurableSet A) :
    (∫⁻ z in arrival G 0 ⁻¹' A, absChange G g h z ∂flightMeasure G h) =
      ∫⁻ z in arrival G (-h) ⁻¹' A, absChange G g (-h) z ∂flightMeasure G (-h) := by
  let f := fun a b : Point => A.indicator (fun x => ENNReal.ofReal |g b - g x|) a
  have m : Measurable (Function.uncurry f) := by
    let S : Set (Point × Point) := Prod.fst ⁻¹' A
    have eq : Function.uncurry f =
        S.indicator (fun p => ENNReal.ofReal |g p.2 - g p.1|) := by
      funext ⟨a,b⟩
      by_cases a' : a ∈ A <;> simp [f,S,a']
    rw [eq]
    exact ((mg.comp measurable_snd).sub (mg.comp measurable_fst)).norm.ennreal_ofReal.indicator
      (ma.preimage measurable_fst)
  rw [← lintegral_indicator (ma.preimage (arrival_continuous G 0).measurable),
    ← lintegral_indicator (ma.preimage (arrival_continuous G (-h)).measurable)]
  apply Eq.trans _ ((flight_reverse G hv h m).trans _)
  · exact lintegral_congr fun z => by
      by_cases a : arrival G 0 z ∈ A <;> simp [f,absChange,a]
  exact lintegral_congr fun z => by
    by_cases a : arrival G (-h) z ∈ A <;> simp [f,absChange,a,abs_sub_comm]

theorem variation_neg (hv : ContDiff ℝ 1 v) (mg : Measurable g) (h : ℝ) :
    variationAt G g (-h) = variationAt G g h := by
  simpa only [preimage_univ,Measure.restrict_univ,variationAt] using
    (change_reverse G hv mg h univ MeasurableSet.univ).symm

private theorem abs_sum (hv : ContDiff ℝ 1 v)
    (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    (mg : Measurable g) (nn : ∀ z, 0 ≤ g z) (cap : ∀ z, g z ≤ C)
    (y h : ℝ) :
    (∫⁻ z in arrival G h ⁻¹' half y true, absChange G g h z ∂flightMeasure G h) +
      (∫⁻ z in arrival G (-h) ⁻¹' half y false, absChange G g (-h) z ∂flightMeasure G (-h)) ≤
      variationAt G g h + 2 * flightTax (v := v) C h := by
  let X := arrival G 0 ⁻¹' half y false
  let Y := arrival G h ⁻¹' half y true
  let Z := arrival G 0 ⁻¹' cutZone v h y
  have mx : MeasurableSet X := (half_measurable ..).preimage (arrival_continuous G 0).measurable
  have my : MeasurableSet Y := (half_measurable ..).preimage (arrival_continuous G h).measurable
  have mz : MeasurableSet Z := (cutZone_measurable hv h y).preimage
    (arrival_continuous G 0).measurable
  have me : Measurable (absChange G g h) :=
    ((mg.comp (arrival_continuous G h).measurable).sub
      (mg.comp (arrival_continuous G 0).measurable)).norm.ennreal_ofReal
  rw [← change_reverse G hv mg h _ (half_measurable ..)]
  apply le_trans _ (add_le_add le_rfl (zone_bill G hv C h y))
  unfold variationAt
  rw [← setLIntegral_const,← lintegral_indicator mz,← lintegral_indicator my,
    ← lintegral_indicator mx,← lintegral_add_left (me.indicator my),← lintegral_add_left me]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hit : z ∈ Y
  · rw [indicator_of_mem hit]
    apply add_le_add le_rfl
    by_cases old : z ∈ X
    · have cross : z ∈ Z := cutZone_travel G hv speed z
        (cut_switch (right := false) old (not_le.mpr (show y < (arrival G h z).1 from hit)))
      rw [indicator_of_mem old,indicator_of_mem cross]
      apply ENNReal.ofReal_le_ofReal
      exact abs_le.mpr ⟨by linarith [nn (arrival G h z),cap (arrival G 0 z)],
        by linarith [nn (arrival G 0 z),cap (arrival G h z)]⟩
    rw [indicator_of_notMem old]
    exact zero_le
  rw [indicator_of_notMem hit,zero_add]
  exact le_add_right (indicator_le_self' (fun _ _ => zero_le) _)

/-- Each side uses its own sign. Reverse the second flight to add
the absolute changes with multiplicity one off the common cut. -/
theorem opposite_prices (hv : ContDiff ℝ 1 v)
    (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    (mg : Measurable g) (nn : ∀ z, 0 ≤ g z) (cap : ∀ z, g z ≤ C)
    (fin : (∫⁻ z, ENNReal.ofReal (g z)) ≠ ∞) (y h : ℝ) :
    2 * (totalPrice G g y true (-h) + totalPrice G g y false h) ≤
      variationAt G g h + 12 * flightTax (v := v) C h := by
  have a := price_target G hv speed mg nn cap fin y true h
  have b := price_target G hv speed mg nn cap fin y false (-h)
  have eq : flightTax (v := v) C (-h) = flightTax (v := v) C h := by
    unfold flightTax
    rw [abs_neg]
  rw [neg_neg,eq] at b
  rw [mul_add]
  apply (add_le_add a b).trans
  rw [add_add_add_comm]
  exact (add_le_add (abs_sum G hv speed mg nn cap y h) le_rfl).trans_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste.Gap
