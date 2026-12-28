module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RawHistory
public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightTests
public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafErrors
public import SquarePacking.WastedSpace.SharpWaste.Gap.RunSnapshot
import Mathlib.Tactic.Linarith

/-! # Choosing the additional observations for the raw history on the same grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q S σ η y B H τ : ℝ} {T : Set ℝ}

def AvoidsArea {v : Point → ℝ} (G : TransverseFlow v s) (L y τ : ℝ)
    (Q : Set Point) (z : ℝ) :=
  ∃ W : Set ℝ, MeasurableSet W ∧ volume W ≤ ENNReal.ofReal τ ∧
    ∀ t ∈ Icc 0 L, t ∉ W → (t, move G y t z) ∉ Q

theorem area_tests {cost : ℝ → ℝ} {E A : ℝ} {Q : Set Point}
    (budget : EntryBudget P.pinwheelCompletion δ (axis j) (f j).flow r cost)
    (hv : ContDiff ℝ 1 ((axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ)))
    (hy : y ∈ Icc s r) (board : Icc 0 L ⊆ Icc s r)
    (mass : (∫ z, cost z) ≤ E) (mq : MeasurableSet Q) (na : 0 ≤ A)
    (area : volume Q ≤ ENNReal.ofReal A) (pt : 0 < τ) :
    OffLines (7 * E + 3 * A / τ) (AvoidsArea (f j).flow L y τ Q) := by
  have swap : MeasurePreserving Prod.swap (volume : Measure Point) volume :=
    Measure.measurePreserving_swap
  have size := (swap.measure_preimage mq.nullMeasurableSet).trans_le area
  obtain ⟨U,mu,cu,ok⟩ :=
    section_loss budget hv hy mass (measurable_swap mq) na size pt
  refine ⟨U,mu,cu,fun z hz => ?_⟩
  obtain ⟨W,mw,cw,test⟩ := ok z hz
  exact ⟨W,mw,cw,fun t ht h' => test t (board ht) h'⟩

theorem history_trace {z : ℝ} {Q : Set Point} {A : Snapshot L y τ}
    (safe : AvoidsArea (f j).flow L y τ Q z)
    (obs : ObservedRun f R j p q y B H τ T z)
    (agree : MatchesRun f R j p q y τ z A) :
    HistoryTrace P (axis (!j)) p (f j).flow ((f j).flow.label (z, y)) A Q := by
  obtain ⟨W,mw,cw,test⟩ := safe
  refine ⟨W ∪ A.bad,mw.union A.measurable,(measure_union_le ..).trans
    ((add_le_add cw A.small).trans_eq (two_mul _).symm),?_⟩
  intro t ht hmem
  refine ⟨⟨ht,obs.1 t ht⟩,test t ht (fun m => hmem (.inl m)),?_⟩
  have eq := agree.2.1 t ht (fun m => hmem (.inr m))
  cases j <;> exact eq

end SquarePacking.WastedSpace.SharpWaste.Gap
