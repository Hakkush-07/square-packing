module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryTests
public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshBand
import Mathlib.Tactic.Linarith

/-! # Charging the travel and tile tests to the observation allowance -/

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

/-- The three exclusions are imposed before choosing the displacement.
Here a is the allowance for the test on entering labels. -/
def observationCost (E area τ radius cost a : ℝ) :=
  7 * E + 3 * area / τ + (E / 1 + 2 * (2 * radius) * E / cost + E + (a + E))

def HistoryTest (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (y τ radius speed cost width : ℝ) (U : Set ℝ) (Q : Set Point) (z : ℝ) :=
  AvoidsArea (f false).flow L y τ Q z ∧
    FlightTest (f true).flow (f false).flow r y radius speed cost width U z

theorem history_tests {cost : ℝ → ℝ} {Q : Set Point} {U : Set ℝ}
    (pair : TransversePair (f true).flow (f false).flow)
    (budget : EntryBudget P.pinwheelCompletion δ .horizontal (f false).flow r cost)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    {E area radius price a width speed : ℝ}
    (mass : (∫ t, cost t) ≤ E) (mq : MeasurableSet Q)
    (na : 0 ≤ area) (size : volume Q ≤ ENNReal.ofReal area)
    (pt : 0 < τ) (pr : 0 < radius) (pc : 0 < price) (small : price ≤ radius)
    (ps : 0 ≤ speed) (slow : ∀ z,
      |TransportDirection.vertical.sectionVelocity (capVelocity P.pinwheelCompletion δ) z| ≤ speed)
    (low : speed ^ 2 ≤ 1 / 2) (pa : 0 ≤ a) (pw : 0 < width) (mu : MeasurableSet U)
    (labels : ENNReal.ofReal (2 * (2 * radius)) * volume U ≤ ENNReal.ofReal width *
      ENNReal.ofReal a) :
    OffLines (observationCost E area τ radius price a)
      (HistoryTest f y τ radius speed price width U Q) := by
  have ne := (integral_nonneg budget.nonneg).trans mass
  have first := area_tests (f := f) (j := false) budget pair.other (board hy) board mass
    mq na size pt
  have second := flight_tests pair budget (board hy) pr pc small ps slow low mass pa pw mu labels
  exact first.both second (by positivity) (by positivity)

/-- The displacement may also be tested against a further predicate
which depends on the fields, cut and exceptional sets. -/
theorem OffLines.extend {b c a : ℝ} {P Q : ℝ → Prop} (test : OffLines b P) (other : OffLines c Q)
    (pb : 0 ≤ b) (pc : 0 ≤ c) (room : b + c ≤ a) :
    OffLines a (fun z => P z ∧ Q z) := by
  obtain ⟨U,mu,cu,h⟩ := test.both other pb pc
  exact ⟨U,mu,cu.trans (ENNReal.ofReal_le_ofReal room),h⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
