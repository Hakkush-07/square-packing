module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanChanges
import Mathlib.Tactic.Ring

/-! # Errors from observations, changing widths and the three physical cuts -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {L cut τ C a b : ℝ} {A B : Snapshot L cut τ}

def leafFlux (F : TransverseFlow v s) (G : TransverseFlow w r) (a b y : ℝ) :=
  stepFlux F y (leafTime F G a y) (leafTime F G b y)

def stepError (F : TransverseFlow v s) (G : TransverseFlow w r)
    (A B : Snapshot L cut τ) (a b y : ℝ) :=
  (exceptions F G A B a b).indicator (leafJac F G a) y + leafFlux F G a b y

namespace TransversePair

variable (h : TransversePair F G)
include h

theorem leaf_flux_measurable (a b : ℝ) : Measurable (leafFlux F G a b) :=
  step_flux_measurable h.smooth (h.time_measurable a) (h.time_measurable b)

theorem leaf_flux_sum {a b : ℕ → ℝ} {I : Finset ℕ} (ord : SeparatedSteps I a b) :
    (∑ i ∈ I, ∫⁻ y, leafFlux F G (a i) (b i) y) ≤ ∫⁻ t, lineFlux v t := by
  rw [← lintegral_finsetSum _ (fun i _ => h.leaf_flux_measurable (a i) (b i))]
  exact partition_flux h.smooth (h.separated ord)

theorem transport_cost (a b : ℝ) (U : Set ℝ) :
    (∫⁻ y in U, leafJac F G a y) ≤
      (∫⁻ y in U, leafJac F G b y) + ∫⁻ y, leafFlux F G a b y := by
  apply le_trans _ (add_le_add le_rfl (setLIntegral_le_lintegral U _))
  rw [← lintegral_add_left (h.jac_measurable b)]
  exact lintegral_mono fun _ => step_jacobian h.smooth left_mem_uIcc right_mem_uIcc

theorem exceptions_measurable (A B : Snapshot L cut τ) (a b : ℝ) :
    MeasurableSet (exceptions F G A B a b) :=
  (((((h.ordered_x a).monotone.measurable A.measurable).union
    ((h.ordered_x b).monotone.measurable B.measurable)).union
      (h.measurable_crossings 0 a b)).union (h.measurable_crossings cut a b)).union
        (h.measurable_crossings L a b)

theorem error_measurable (A B : Snapshot L cut τ) (a b : ℝ) :
    Measurable (stepError F G A B a b) :=
  ((h.jac_measurable a).indicator (h.exceptions_measurable A B a b)).add
    (h.leaf_flux_measurable a b)

theorem error_bound (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    (A B : Snapshot L cut τ) (a b : ℝ) :
    (∫⁻ y, stepError F G A B a b y) ≤
      4 * ENNReal.ofReal τ + 2 * (∫⁻ y, leafFlux F G a b y) +
        8 * cutFlux v G 0 a b + 8 * cutFlux v G cut a b + 8 * cutFlux v G L a b := by
  unfold stepError
  rw [lintegral_add_right _ (h.leaf_flux_measurable a b),
    lintegral_indicator (h.exceptions_measurable A B a b)]
  have bad (D : Snapshot L cut τ) (c : ℝ) :
      leafMass F G c D.bad ≤ 2 * ENNReal.ofReal τ :=
    (h.mass_upper c D.measurable).trans (mul_le_mul_right D.small _)
  have end' := (h.transport_cost a b (leafX F G b ⁻¹' B.bad)).trans
    (add_le_add (bad B b) le_rfl)
  have both := (lintegral_union_le (leafJac F G a) _ _).trans (add_le_add (bad A a) end')
  have add {U : Set ℝ} {e : ℝ≥0∞} (z : ℝ) (le : (∫⁻ y in U, leafJac F G a y) ≤ e) :=
    (lintegral_union_le (leafJac F G a) _ _).trans (add_le_add le (h.cut_mass speed z a b))
  apply (add_le_add (add L (add cut (add 0 both))) le_rfl).trans_eq
  ring

theorem errors (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    {a b : ℕ → ℝ} {I : Finset ℕ} (ord : SeparatedSteps I a b)
    (A B : ℕ → Snapshot L cut τ) :
    (∫⁻ y, ∑ i ∈ I, stepError F G (A i) (B i) (a i) (b i) y) ≤
      I.card * (4 * ENNReal.ofReal τ) + 26 * ∫⁻ t, lineFlux v t := by
  rw [lintegral_finsetSum _ (fun i _ => h.error_measurable _ _ _ _)]
  apply (Finset.sum_le_sum fun i _ => h.error_bound speed (A i) (B i) (a i) (b i)).trans
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have charge (z : ℝ) := mul_le_mul_right (sum_cut_flux v G z ord) (8 : ℝ≥0∞)
  apply (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_right (h.leaf_flux_sum ord) _)) (charge 0)) (charge cut)) (charge L)).trans_eq
  ring

end TransversePair

end SquarePacking.WastedSpace.SharpWaste.Gap
