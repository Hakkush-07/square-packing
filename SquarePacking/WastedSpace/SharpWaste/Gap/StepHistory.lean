module

public import SquarePacking.WastedSpace.SharpWaste.Gap.VisitArea
public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing the actual high tiles with the start of a single step -/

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

/-- Both the interval comparison and the clean observation are imposed
at the initial abscissa. -/
def HistoryTrace (P : Packing (Fin n) L L) (d : TransportDirection) (p : ℝ)
    (G : TransverseFlow w r) (c : ℝ) (A : Snapshot L cut τ) (Q : Set Point) :=
  ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ 2 * ENNReal.ofReal τ ∧
    ∀ x ∈ Icc 0 L, x ∉ U → let z := (x, G.position x c)
      z ∈ rect L L ∧ z ∉ Q ∧ high P d p z =
        (A.run false ∪ A.run true).indicator (fun _ => (1 : ℝ)) x

def stepHistory (P : Packing (Fin n) L L) (d : TransportDirection) (p : ℝ)
    (F : TransverseFlow v s) (G : TransverseFlow w r) (A : Snapshot L cut τ) (a b l : ℝ) :=
  let x := leafX F G a l
  let pred := (A.run false ∪ A.run true).indicator (fun _ => (1 : ℝ)) x
  (Icc 0 L).indicator (fun _ =>
    rawFlight P d p pred F l (leafTime F G a l) (leafTime F G b l)) x

theorem step_history (h : TransversePair F G) (clean : CleanBits P d p Q bit)
    (read : HistoryTrace P d p G a A Q)
    (short : ∀ l, leafX F G a l ∈ Icc 0 L →
      |leafTime F G b l - leafTime F G a l| ≤ D) :
    let V := ∫⁻ l, visitCost F Q l (leafTime F G a l) (leafTime F G b l)
    (∫⁻ l, stepHistory P d p F G A a b l) ≤ V +
      ENNReal.ofReal D * (2 * V + (∫⁻ l, leafFlux F G a b l) + 4 * ENNReal.ofReal τ) := by
  intro V
  obtain ⟨U,mu,cu,ok⟩ := read
  let e := (leafX F G a ⁻¹' U).indicator (leafJac F G a)
  have me : Measurable e := (h.jac_measurable a).indicator ((h.ordered_x a).monotone.measurable mu)
  have ce : (∫⁻ l, e l) ≤ 4 * ENNReal.ofReal τ := by
    rw [lintegral_indicator ((h.ordered_x a).monotone.measurable mu)]
    exact (h.mass_upper a mu).trans ((mul_le_mul_right cu 2).trans_eq (by ring))
  let g := fun l => visitCost F Q l (leafTime F G a l) (leafTime F G b l)
  have mg : Measurable g :=
    visit_measurable h.smooth clean.measurable (h.time_measurable a) (h.time_measurable b)
  calc
    _ ≤ ∫⁻ l, g l + ENNReal.ofReal D * (2 * g l + leafFlux F G a b l + e l) := by
      apply lintegral_mono
      intro l
      unfold stepHistory
      dsimp only
      by_cases inside : leafX F G a l ∈ Icc 0 L
      · rw [indicator_of_mem inside]
        apply clean.flight_error h.smooth h.slow _ _ (short l inside)
        · by_cases inRun : leafX F G a l ∈ A.run false ∪ A.run true <;> simp [inRun]
        by_cases failed : leafX F G a l ∈ U
        · exact .inl (le_of_eq (indicator_of_mem
            (show l ∈ leafX F G a ⁻¹' U from failed) (leafJac F G a)).symm)
        obtain ⟨mem,good,eq⟩ := ok _ inside failed
        rw [h.along]
        exact .inr ⟨good,(clean.agree _ good mem).trans eq⟩
      rw [indicator_of_notMem inside]
      exact zero_le
    _ ≤ _ := by
      rw [lintegral_add_left mg,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right _ me,lintegral_add_right _ (h.leaf_flux_measurable a b),
        lintegral_const_mul _ mg]
      exact add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl ce) _)

end SquarePacking.WastedSpace.SharpWaste.Gap
