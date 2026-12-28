module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunningCharge
import Mathlib.Tactic.Linarith

/-! # Replacing the sampled bit by the running union on a growth step -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {n : ℕ} {L p cut τ : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection} {Q : Set Point} {bit : Point → ℝ}
    {A : Snapshot L cut τ} {a b D : ℝ}

def unionFlight (P : Packing (Fin n) L L) (d : TransportDirection) (p : ℝ)
    (F : TransverseFlow v s) (G : TransverseFlow w r) (Lcut : ℝ) (side : Bool)
    (o a b : ℝ) (U : Set ℝ) (l : ℝ) :=
  let V := (leafX F G o ⁻¹' insideSpan L Lcut side) \ changedSpan F G L Lcut o a
  let pred := U.indicator (fun _ => (1 : ℝ)) l
  V.indicator (fun _ => ∫⁻ t in uIoc (leafTime F G a l) (leafTime F G b l),
    leafJac F G o l * bitError P d p pred (F.position t l, t)) l

theorem union_step {o : ℝ} {U : Set ℝ} {side : Bool}
    (pair : TransversePair F G) (hc : cut ∈ Icc 0 L) (mu : MeasurableSet U)
    (sub : A.labels F G a side ⊆ U)
    (short : ∀ l, leafX F G a l ∈ Icc 0 L →
      |leafTime F G b l - leafTime F G a l| ≤ D) :
    (∫⁻ l, unionFlight P d p F G cut side o a b U l) ≤
      (∫⁻ l, originHistory P d p F G A side o a b l) +
        ENNReal.ofReal D * ∫⁻ l in U \ A.labels F G a side, leafJac F G o l := by
  let W := U \ A.labels F G a side
  let V := (leafX F G o ⁻¹' insideSpan L cut side) \ changedSpan F G L cut o a
  have mw : MeasurableSet W := mu.diff (A.labels_measurable pair _ _)
  have m := (pair.jac_measurable o).indicator mw
  have m' : Measurable (fun l => ENNReal.ofReal D * W.indicator (leafJac F G o) l) :=
    measurable_const.mul m
  rw [← lintegral_indicator mw,← lintegral_const_mul _ m,← lintegral_add_right _ m']
  apply lintegral_mono
  intro l
  by_cases keep : l ∈ V
  · by_cases bad : l ∈ W
    · have hit := same_span (side := side) (show leafX F G o l ∈ _ from keep.1) keep.2
      have inside := (span_prediction A hc hit).1
      apply le_add_left
      rw [indicator_of_mem bad,unionFlight,indicator_of_mem keep,indicator_of_mem bad.1]
      have len : volume (uIoc (leafTime F G a l) (leafTime F G b l)) ≤ ENNReal.ofReal D := by
        rw [uIoc,Real.volume_Ioc,max_sub_min_eq_abs]
        exact ENNReal.ofReal_le_ofReal (short l inside)
      apply le_trans _ (mul_le_mul_left len _)
      rw [mul_comm (volume _),← setLIntegral_const]
      exact lintegral_mono fun _ => mul_le_of_le_one_right'
        (bit_error_le (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) _)
    have eq : U.indicator (fun _ => (1 : ℝ)) l =
        (A.labels F G a side).indicator (fun _ => (1 : ℝ)) l := by
      by_cases m : l ∈ A.labels F G a side
      · rw [indicator_of_mem m,indicator_of_mem (sub m)]
      rw [indicator_of_notMem m,indicator_of_notMem (show l ∉ U from fun h => bad ⟨h,m⟩)]
    rw [unionFlight,eq]
    exact le_add_right le_rfl
  rw [unionFlight,indicator_of_notMem keep]
  exact zero_le

end SquarePacking.WastedSpace.SharpWaste.Gap
