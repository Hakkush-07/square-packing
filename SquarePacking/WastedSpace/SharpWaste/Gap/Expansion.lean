module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disappearance of the phase integral on the expanding fronts
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- A point in a pair of quarter intervals carries the initial unit
phase and the amount of time spent in the reconstructed high interval.
Coordinate units are w for both time and length. -/
structure Entry where
  z : ℝ
  time : ℝ
  phase : ℂ
  unit : ‖phase‖ = 1

def Entry.finalPhase (x : Entry) (b : ℝ) := x.phase * gridPhase (b - x.time)

/-- On the product of the first and last quarters, the entry times are
ordered by the front speed. The spatial coordinate may be reflected. -/
def Timed (b : ℝ) (a c : Entry) :=
  a.z ≤ b ^ 2 / 4 ∧ 3 * b ^ 2 / 4 ≤ c.z ∧
    c.z - a.z ≤ c.time - a.time + b ^ 2 / 6 ∧
    0 ≤ a.time ∧ c.time ≤ 2 * b

theorem Timed.delay {b : ℝ} (small : b ≤ 1 / 16) {a c : Entry} (h : Timed b a c) :
    4 * b ^ 2 / 3 ≤ ‖a.phase - c.phase‖ + ‖a.finalPhase b - c.finalPhase b‖ := by
  obtain ⟨l,r,v,p,q⟩ := h
  obtain ⟨lo,hi⟩ := entry_delay (δ := b ^ 2) (x := 0) (by simpa using l)
    (by simpa using r) v le_rfl p q small
  exact initial_cost a.unit (sq_nonneg b) (by linarith) (by linarith)

/-- The measure ν counts selected anchors over all regular expansions.
Its mass need not be small or large. The terminal discrepancy is charged
on the good pairs only. -/
theorem expansion_cost {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (μ : Measure Point) [IsProbabilityMeasure μ]
    {b : ℝ} (sb : b ≤ 1 / 16)
    (a c : α → Point → Entry) (S : Set Point) (ms : MeasurableSet S)
    (mass : 1 / 16 ≤ μ.real S)
    (good : ∀ᵐ x ∂ν, ∀ y ∈ S, Timed b (a x y) (c x y)) :
    let d := fun x y => ‖(a x y).phase - (c x y).phase‖
    let e := fun x => S.indicator fun y => ‖(a x y).finalPhase b - (c x y).finalPhase b‖
    let paid := fun x => min (b ^ 2) (∫ y, d x y ∂μ)
    let error := fun x => ∫ y, e x y ∂μ
    (∀ᵐ x ∂ν, Integrable (d x) μ ∧ Integrable (e x) μ) →
    Integrable paid ν → Integrable error ν →
    b ^ 2 / 12 * ν.real univ ≤ (∫ x, paid x ∂ν) + ∫ x, error x ∂ν := by
  intro d e paid error h ib ie
  apply swept_cost ν (δ := b ^ 2) (fun x => ∫ y, d x y ∂μ) error ib ie
  filter_upwards [good,h] with x timed integrable
  obtain ⟨i,j⟩ := integrable
  apply clip_cost S ms (measure_ne_top μ _) mass (sq_nonneg b) (d x) (e x) i j
    (fun _ => norm_nonneg _) (indicator_nonneg (fun _ _ => norm_nonneg _))
  intro y hy
  rw [show e x y = _ from indicator_of_mem hy _]
  exact (timed y hy).delay sb

end SquarePacking.WastedSpace.SharpWaste.Gap
