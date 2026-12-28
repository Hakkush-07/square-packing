module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightTurns
import Mathlib.Tactic.Linarith

/-! # Phase transport on a swept region with a local waste allowance -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

variable {s l r : ℝ}

def FlightEstimate (F : TransverseFlow (returnVelocity P δ) s) (σ γ l r : ℝ)
    (G : Set ℝ) (E : ℝ → ℝ≥0∞) :=
  ∀ y ∈ G, ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, ∀ q, Prediction P δ σ γ q →
    let C := fun t => flightCharacter P γ (F.sectionPath y t)
    ‖C b - C a * gridPhase (flightTurns F q y a b)‖ₑ ≤ E y

def FlightRegion (F : TransverseFlow (returnVelocity P δ) s)
    (l r : ℝ) (G : Set ℝ) (D U : Set Point) :=
  MeasurableSet G ∧ MeasurableSet D ∧ MeasurableSet U ∧
    ∀ y ∈ G, ∀ t ∈ Icc l r, 1 / 2 ≤ F.jacobian t y ∧ F.sectionPath y t ∈ D ∧
      disk (F.sectionPath y t) 10 ∩ sectionHoles P.pinwheelCompletion .vertical ⊆ U

private theorem pay_trajectory {v : Point → ℝ} (F : TransverseFlow v s)
    (w : Point → ℝ≥0∞) (D : Set Point) {y a b : ℝ}
    (inside : ∀ t ∈ Icc l r, 1 / 2 ≤ F.jacobian t y ∧ F.sectionPath y t ∈ D)
    (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    (∫⁻ t in uIoc a b, w (F.sectionPath y t)) ≤ 2 * F.weightedCost (D.indicator w) y := by
  rw [TransverseFlow.weightedCost,← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  apply le_trans _ (setLIntegral_le_lintegral (uIoc a b) _)
  apply setLIntegral_mono' measurableSet_Ioc
  intro t ht
  obtain ⟨jac,mem⟩ := inside t ⟨(le_min ha.1 hb.1).trans ht.1.le,
    ht.2.trans (max_le ha.2 hb.2)⟩
  have slow : 1 ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (F.jacobian t y) := by
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
    exact_mod_cast ENNReal.ofReal_le_ofReal
      (show (1 : ℝ) ≤ 2 * F.jacobian t y by linarith)
  rw [← mul_assoc,indicator_of_mem (show (F.position t y,t) ∈ D from mem)]
  simpa only [one_mul,TransverseFlow.sectionPath] using mul_le_mul_left slow (w (F.sectionPath y t))

/-- Endpoints may depend on the label, and can be in either order.
The same allowance covers the binary and the smooth phase prediction. -/
theorem phase_flight :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {n : ℕ} {L δ σ γ s l r : ℝ} {P : Packing (Fin n) L L},
      0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → PhaseAngles P δ σ γ →
      ∀ (F : TransverseFlow (returnVelocity P δ) s) {G D U}, FlightRegion F l r G D U →
      ∃ E, Measurable E ∧ FlightEstimate F σ γ l r G E ∧
        (∫⁻ y, E y) ≤ A * volume U + ENNReal.ofReal (2 * π) *
          (2 * ∫⁻ z in D, ENNReal.ofReal (sourceError P δ σ γ z)) := by
  obtain ⟨A,fa,residual⟩ := packing_residual
  refine ⟨A,fa,?_⟩
  intro n L δ σ γ s l r P hl hp hs shape F G D U area
  obtain ⟨mg,md,mu,zone⟩ := area
  have small (i) : (P.pinwheelCompletion i).inclination ≤ δ / 2 := by
    rcases i with i|i
    · exact shape.small i
    rw [show (P.pinwheelCompletion (.inr i)).inclination = 0 from
      gridSquare_inclination (i.1.gridIndex i.2)]
    positivity
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨R,mr,cost,ok⟩ := residual _ hd hp hs .vertical F mg
    (fun y hy t ht => (zone y hy t ht).1) (fun _ _ _ _ i _ => small i)
    mu (fun y hy t ht => (zone y hy t ht).2.2)
  let w := fun z => ENNReal.ofReal (sourceError P δ σ γ z)
  have mw : Measurable (D.indicator w) :=
    (sourceError_measurable hl hp hs shape).ennreal_ofReal.indicator md
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  obtain ⟨_,_,flow⟩ := packing_flow
  have cv : ContDiff ℝ 1 (returnVelocity P δ) := (flow _ hd hp cap .vertical).1
  refine ⟨fun y => R y + ENNReal.ofReal (2 * π) * (2 * F.weightedCost (D.indicator w) y),
    mr.add (measurable_const.mul (measurable_const.mul (F.measurable_weightedCost cv mw))),?_,?_⟩
  · intro y hy a ha b hb q model
    apply (model.character_error shape hl hp hs F y a b).trans
    apply add_le_add (ok y hy a ha b hb)
    exact mul_le_mul_right (pay_trajectory F w D
      (fun t ht => ⟨(zone y hy t ht).1,(zone y hy t ht).2.1⟩) ha hb) _
  rw [lintegral_add_left mr,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
    F.lintegral_weightedCost cv mw,lintegral_indicator md]
  exact add_le_add cost le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
