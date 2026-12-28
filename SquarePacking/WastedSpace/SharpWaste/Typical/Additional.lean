module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Boards
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Charges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retaining further tests on the very same windows
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter ThreeAngles FourAngles Topology Real

/-- Keep the windows, the six charges, and the density on *all* retained
labels together so that later restrictions use the very same budget. -/
def Budget {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (δ ε : ℝ)
    (test : TransportDirection → ℝ → ℝ → ℝ → ((ℝ → ℝ) → Prop) → Prop) :=
  let E := L ^ (3 / 5 : ℝ)
  ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Tube P.pinwheelCompletion δ)
    (R : ι → Work) (long : ι → Bool) (W μ : ℝ) (ν : ι → Measure ℝ),
    Parallel Q ∧ (∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ν i)) ∧
    (∃ m s K e, Selection Q R long L m s W K e) ∧
    six Q R long W μ ν / ENNReal.ofReal E ≤ ENNReal.ofReal (2 * (P.waste / E) + ε) ∧
    ∀ j, test j (normalized E (baseCost Q R long W μ j))
      (normalized E (peakCost Q R long W μ j)) (normalized E (returnCost Q R long ν j))
      (Pays Q R long μ j (rootScale L))

/-- A further property of the same window family, tested at the
normalized high inclination d and board precision ε. -/
abbrev Additional :=
  ∀ {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L} {ι : Type},
    (ι → Tube P.pinwheelCompletion δ) → (ι → Work) → (ι → Bool) → ℝ → ℝ → ℝ → ℝ → Prop

def together (M lo hi H : ℝ) (extra : Additional) : Specification where
  bound := M
  test := by
    intro n L δ P ι i Q R flag W μ ν j a ε E
    exact (tests M lo hi H).test P Q R flag W μ ν j a ε E ∧
      ∀ d ∈ Icc lo hi, HighAt P H d → extra Q R flag W μ d ε

def plain : Additional := fun _ _ _ _ _ _ _ => True

theorem plain_families {a M lo hi H : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pl : 0 < lo) : SpanFamilies a (together M lo hi H plain) := by
  intro ε pe
  filter_upwards [board_families (hi := hi) (H := H) ha hu hm pl ε pe] with k setup
  intro L E n P w
  obtain ⟨δ,ι,i,Q,R,long,W,μ,ν,dis,law,sel,cost,both⟩ := setup P w
  exact ⟨δ,ι,i,Q,R,long,W,μ,ν,dis,law,sel,cost,fun j => ⟨both j,fun _ _ _ => trivial⟩⟩

/-- The additional conclusion and the six stability bounds refer to
the same family that supplies the variation densities. -/
def Bundle (extra : Additional) {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (δ ε r η d : ℝ)
    (test : TransportDirection → ℝ → ℝ → ℝ → ((ℝ → ℝ) → Prop) → Prop) :=
  let E := L ^ (3 / 5 : ℝ)
  ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Tube P.pinwheelCompletion δ)
    (R : ι → Work) (long : ι → Bool) (W μ : ℝ) (ν : ι → Measure ℝ),
    Parallel Q ∧ (∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ν i)) ∧
    (∃ m s K e, Selection Q R long L m s W K e) ∧
    six Q R long W μ ν / ENNReal.ofReal E ≤ ENNReal.ofReal (2 * (P.waste / E) + ε) ∧
    balanced Q R long W μ ν r η d E ∧ extra Q R long W μ d ε ∧
    ∀ j, test j (normalized E (baseCost Q R long W μ j))
      (normalized E (peakCost Q R long W μ j)) (normalized E (returnCost Q R long ν j))
      (Pays Q R long μ j (rootScale L))

theorem Bundle.budget {n : ℕ} {L δ ε r η d : ℝ} {P : Packing (Fin n) L L}
    {extra : Additional} {test : TransportDirection → ℝ → ℝ → ℝ → ((ℝ → ℝ) → Prop) → Prop}
    (h : Bundle extra P δ ε r η d test) : Budget P δ ε test := by
  obtain ⟨ι,i,Q,R,long,W,μ,ν,dis,law,sel,cost,_,_,both⟩ := h
  exact ⟨ι,i,Q,R,long,W,μ,ν,dis,law,sel,cost,both⟩

end SquarePacking.WastedSpace.SharpWaste.Typical
