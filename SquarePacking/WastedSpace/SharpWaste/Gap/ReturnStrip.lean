module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SweepCut
public import SquarePacking.WastedSpace.SharpWaste.Gap.CrossingCost
public import SquarePacking.WastedSpace.SharpWaste.Gap.BufferMass
import Mathlib.Tactic.Linarith

/-! # Return variation on the span pointing away from the exchanged band -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q t y l u w S σ η ζ c B a V sign m : ℝ}
    {ν μ : Measure Point}

def returnLoss (p q x S η ζ w σ W : ℝ) :=
  let b := q * (1 / x ^ 6)
  let cap := ENNReal.ofReal ((4 * (S * x ^ 24) + η * x ^ 24) * (p - 2 * b))
  ENNReal.ofReal w * cap - restartFloor p q x w S η ζ + 2 * bufferMass p b x σ W

/-- A single cut suffices for the outward span. This bound includes
the entire restarted variation on the enlarged set, even when the
set is not a union of strips. -/
theorem SweptFloor.outward (lower : SweptFloor f R j y l u p q w S η ζ)
    (pair : FieldPair f R (!j) p q S η ν μ)
    (budget : RunBudget f R p q S σ η)
    (small : SmallBuffer P x a σ B (across (axis (!j))) c)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8)
    (nt : 0 ≤ t) (tb : t ≤ q * (1 / x ^ 6)) (sep : 2 * (q * (1 / x ^ 6)) < p)
    (single : SingleHigh P.pinwheelCompletion δ t p) (floor : √(2 * a) / 2 / x ^ 6 ≤ p)
    (step : 0 < w) (room : w ≤ B * x ^ 12) (orient : |sign| = 1)
    (travel : ∀ t z, |(f j).flow.position t z - z| ≤ V)
    (apart : ∀ z ∈ Icc l u, B * x ^ 12 + 2 * V ≤ sign * (z - c))
    (margin : m + (3 * x ^ 2 + 7) + 2 * w < B * x ^ 12)
    {Y : Set Point} (side : ∀ z ∈ Y, sign * (z.2 - c) ≤ m) :
    ENNReal.ofReal w * μ (testMargin x (!j) Y) ≤ returnLoss p q x S η ζ w σ P.waste := by
  obtain ⟨U,mu,sw,cross,far⟩ := sweep_cut (j := !j) (y := y) (f j).flow
    step room orient travel apart margin side
  obtain ⟨_,_,smooth⟩ := packing_flow
  let d := axis (!j)
  have hv := (smooth _ (P.pinwheelCompletion_disjoint hl hl) hp hs d).1
  let b := q * (1 / x ^ 6)
  let G := restartField (windows f) R (long f) d p b
  have nn (z) : 0 ≤ G (d.physical z) :=
    mul_nonneg (sub_pos.mpr sep).le (le_min zero_le_one (le_max_left ..))
  have mt : MeasurableSet (timeBuffer c (B * x ^ 12)) :=
    measurableSet_le (measurable_snd.sub measurable_const).norm measurable_const
  have my : MeasurableSet (testMargin x (!j) Y) := Metric.isClosed_cthickening.measurableSet
  have outside := pair.2.2.2.cut hv nn step my mt cross far
  have lo := lower U mu sw
  have cost := small.reading_mass (budget.2.2.2.1.2.2.2 (!j)) hl hp hs nt tb sep single floor
  rw [read_physical] at lo cost
  have used := (lo.trans outside).trans (add_le_add le_rfl (mul_le_mul_right cost _))
  have le := add_le_add (le_refl (ENNReal.ofReal w * μ (testMargin x (!j) Y))) used
  rw [← add_assoc,← mul_add,measure_add_measure_compl my] at le
  have sum := le.trans (add_le_add (mul_le_mul_right pair.2.1 _) le_rfl)
  unfold returnLoss
  apply ENNReal.le_of_add_le_add_right (show restartFloor p q x w S η ζ ≠ ∞ from
    ENNReal.ofReal_ne_top)
  rw [add_right_comm (_ - _)]
  exact sum.trans (add_le_add (le_tsub_add ..) le_rfl)

end SquarePacking.WastedSpace.SharpWaste.Gap
