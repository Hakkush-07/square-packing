module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PaidSpans

/-! # Restricting the return test to the swept region -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Real Spans.Joint

variable {n : ℕ} {L s p b y l u τ z h D : ℝ} {j : Bool}
    {P : Packing (Fin n) L L} {v : Point → ℝ} {F : TransverseFlow v s}
    {V : ℝ → ℝ → ℝ} {Y : Set Point}

/-- Coordinates are exchanged at the return test. -/
def Swept (F : TransverseFlow v s) (y l u : ℝ) (Y : Set Point) :=
  ∀ z ∈ Icc l u, ∀ t : ℝ, (t, move F y t z) ∈ Y

def restrictSignal (Y : Set Point) (V : ℝ → ℝ → ℝ) (t x : ℝ) :=
  Y.indicator (fun w => V w.2 w.1) (x,t)

theorem restrict_reading (Y : Set Point) (V : ℝ → ℝ → ℝ) (nb : 0 ≤ b) (sep : 2 * b < p) :
    reading (restrictSignal Y V) p b = Y.indicator (reading V p b) := by
  funext z
  by_cases hz : z ∈ Y
  · simp [reading,restrictSignal,hz]
  simp [reading,restrictSignal,hz,truncate_low sep nb]

theorem Reliable.restrict (ok : Reliable P j F V p b y τ z) (sweep : Swept F y l u Y)
    (hz : z ∈ Icc l u) : Reliable P j F (restrictSignal Y V) p b y τ z := by
  obtain ⟨W,mw,cw,test⟩ := ok
  exact ⟨W,mw,cw,fun t ht hi => by
    simpa only [restrictSignal,indicator_of_mem (sweep z hz t)] using test t ht hi⟩

/-- Deleting possible landing values can only decrease the neighbor cost. -/
theorem NeighborCost.restrict {w : Point → ℝ≥0∞}
    (fee : NeighborCost F (reading V p b) P j p D h w)
    (Y : Set Point) (nb : 0 ≤ b) (sep : 2 * b < p) :
    NeighborCost F (reading (restrictSignal Y V) p b) P j p D h w := by
  rw [restrict_reading Y V nb sep]
  intro a u t k hk close low
  by_cases hz : land F k (t,a) ∈ Y
  · rw [indicator_of_mem hz]
    exact fee a u t k hk close low
  rw [indicator_of_notMem hz,ENNReal.ofReal_zero]
  exact zero_le

end SquarePacking.WastedSpace.SharpWaste.Gap
