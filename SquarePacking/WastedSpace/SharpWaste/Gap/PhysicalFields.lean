module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HighGrid
public import SquarePacking.WastedSpace.SharpWaste.Gap.RunError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical variation control for all four selected fields
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}
    {p q S σ η μ : ℝ} {j : Bool}

def longField (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p b μ : ℝ) (z : Point) :=
  (p - 2 * b) * truncate p b (longReading f R j μ ((axis j).physical.symm z))

theorem long_as_grid (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p b μ : ℝ) :
    longField f R j p b μ = restartField (highGrid f j μ) (gridWork f R j)
      (fun _ => false) (axis j) p b := by
  funext z
  simp only [longField,restartField,high_reading]

theorem long_measurable {b : ℝ} (hl : 0 ≤ L) (hp : 0 < δ) (prep : Prepared f R) :
    Measurable (longField f R j p b μ) := by
  obtain ⟨⟨e,c,ready⟩,_⟩ := prep
  have m : Measurable (longReading f R j μ) := by
    classical
    unfold longReading
    apply Finset.measurable_fun_sum
    intro i _
    let T := (f j).large i
    let U := gridWork f R j i
    obtain ⟨B,H,r⟩ := ready ⟨j,.inl i⟩
    change T.Ready U ρ e c B H at r
    have cont := high_continuous (μ := μ) hl hp r ((f j).retained.tube i).transform
    have ml : MeasurableSet {z | live f R j z i} :=
      (measurableSet_Icc.preimage measurable_snd).inter
        ((measurableSet_lt ((T.F.continuous_trajectory T.a).measurable.comp measurable_snd)
          measurable_fst).inter (measurableSet_lt measurable_fst
          ((T.F.continuous_trajectory T.b).measurable.comp measurable_snd)))
    exact Measurable.ite ml (cont.measurable.comp measurable_snd) measurable_const
  exact measurable_const.mul (measurable_const.min (measurable_const.max
    (((m.comp (axis j).physical.symm.continuous.measurable).sub_const b).div_const _)))

/-- Physical mass of both fields, and the finite-distance upper bound
and localization implication for every signed displacement. -/
def FieldPair (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p q S η : ℝ) (ν₁ ν₂ : Measure Point) :=
  let b := q * (1 / x ^ 6)
  let C := ENNReal.ofReal ((4 * (S * x ^ 24) + η * x ^ 24) * (p - 2 * b))
  ν₁ univ ≤ ENNReal.ofReal (1 + 1 / x ^ 5) * C ∧ ν₂ univ ≤ C ∧
    Localizes (axis j) (f j).flow (longField f R j p b (1 / x ^ 7)) ν₁ (p - 2 * b) ∧
    Localizes (axis j) (f j).flow (restartField (windows f) R (long f) (axis j) p b) ν₂
      (p - 2 * b)

def FieldControl (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p q S η : ℝ) :=
  ∃ ν₁ ν₂, FieldPair f R j p q S η ν₁ ν₂

/-- Retain the individual time measures. Both directions share the same
restarted family. The long family uses the clipped high profile on the
original walls, with no further choice of working intervals. -/
theorem RunBudget.measured_fields (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle) (px : 0 < x)
    (sep : 2 * (q * (1 / x ^ 6)) < p) :
    ∃ ν' : Index f → Measure ℝ,
      (∀ i, TimeMeasure ((windows f i).value (R i)) (R i).first (R i).last (ν' i)) ∧
      ∀ j, let T := highGrid f j (1 / x ^ 7)
           let U := gridWork f R j
           ∃ ν : ↥(f j).grid → Measure ℝ,
             (∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (ν i)) ∧
             FieldPair f R j p q S η (movingMeasure T U (fun _ => false) ν (axis j))
               (movingMeasure (windows f) R (long f) ν' (axis j)) := by
  obtain ⟨ν',law',tot⟩ := budget.2.2.2.2.1
  refine ⟨ν',law',?_⟩
  intro j T U
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  obtain ⟨_,_,smooth⟩ := packing_flow
  have hv := (smooth _ hd hp hs (axis j)).1
  have speed (z : Point) : |(axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ) z| ≤ 1 :=
    (flow_speed hd hp hs _ z).trans (by unfold slopeCutoffAngle at cap; linarith [pi_le_four])
  obtain ⟨ν,law,fin,wide⟩ := grid_measure hl hp hs px budget j (by positivity : 0 ≤ 1 / x ^ 7)
  obtain ⟨_,_,_,prep,_,_,peak,_⟩ := budget
  have ml := long_measurable (j := j) (p := p) (b := q * (1 / x ^ 6)) (μ := 1 / x ^ 7)
    hl hp prep
  obtain ⟨⟨e,c,ready⟩,ft,pieces,_⟩ := prep
  have cost := wide.trans (mul_le_mul_right (peak j) _)
  have total := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) cost
  refine ⟨ν,law,cost,tot (axis j),?_,?_⟩
  · rw [long_as_grid] at ml ⊢
    exact restart_region hv speed ml sep law fin total
  exact restart_region hv speed (restart_measurable (pieces j)) sep law'
    (selected_finite ready ft law') (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tot _))

theorem RunBudget.fields (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle) (px : 0 < x)
    (sep : 2 * (q * (1 / x ^ 6)) < p) (j : Bool) : FieldControl f R j p q S η := by
  obtain ⟨_,_,both⟩ := budget.measured_fields hl hp cap px sep
  obtain ⟨_,_,pair⟩ := both j
  exact ⟨_,_,pair⟩

/-- The intervals, charge bounds and four physical variation estimates
use the same cuts and the same working windows. -/
theorem PrincipalRuns.fields {B τ y l u z i j : ℝ}
    (runs : PrincipalRuns P δ p x q S σ B η τ y l u z i j)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle) (px : 0 < x) :
    ∃ s v M α N k K J A ρ ξ D h γ Z : ℝ,
      ∃ (f : Matched P x s v δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work),
        RunBudget f R p q S σ η ∧ (∀ dir, FieldControl f R dir p q S η) ∧
        RunBand f R true p q y l u (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12) ∧
        RunBand f R false p q z i j (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12) := by
  obtain ⟨sep,s,v,M,α,N,k,K,J,A,ρ,ξ,D,h,γ,Z,f',R',budget,bands⟩ := runs
  exact ⟨s,v,M,α,N,k,K,J,A,ρ,ξ,D,h,γ,Z,f',R',budget,budget.fields hl hp cap px sep,bands⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
