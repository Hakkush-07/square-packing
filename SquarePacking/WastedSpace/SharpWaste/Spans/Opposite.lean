module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One charge for the two signs

The coordinates on the board enter only through the transverse
strip. No disjointness is required between the vertical and
horizontal families.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

variable {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ velField reading} {R : Work} {ν : Measure ℝ}
    {χ ψ g : ℝ → ℝ} {K : ℝ}
variable {α : Type*} {S : Finset α} {T : α → Tube tile δ velField reading} {U : α → Work}
    {d : TransportDirection} {v : Point → ℝ} {A : ℝ}
variable {φ : ℝ → ℝ} {Z : ℝ} {μ : α → Measure ℝ}

def gainSum (S : Finset α) (T : α → Tube tile δ velField reading) (U : α → Work)
    (χ ψ : ℝ → ℝ) (h : ℝ) :=
  ∑ i ∈ S, gain (T i) (U i) (testWeight (T i) χ ψ) h

def residual (Z K A : ℝ) (v : Point → ℝ) (ψ φ g : ℝ → ℝ) :=
  (tail Z K A v ψ g + tail Z K A v ψ g) + (tail Z K A v φ g + tail Z K A v φ g)

theorem Pieces.errors (p : Pieces S T U d K)
    (hv : ContDiff ℝ 1 (d.sectionVelocity velField))
    (na : 0 ≤ A) (vel : ∀ z, |d.sectionVelocity velField z| ≤ A)
    (c : Gate χ) (a : Mask ψ g) (mg : Measurable g) (nk : 0 ≤ K)
    (bound : SectionBound S T U Z) (h : ℝ) :
    (∑ i ∈ S, error (T i) (U i) χ ψ g K h) ≤
      let u := tail Z K A (d.sectionVelocity velField) ψ g
      ENNReal.ofReal |h| * (u + u) := by
  dsimp only [error]
  rw [Finset.sum_add_distrib,mul_add]
  have f := p.total_payment hv na vel c a mg nk bound
  exact add_le_add (f h) (by simpa only [abs_neg] using f (-h))

theorem Pieces.opposite (p : Pieces S T U d K)
    (hv : ContDiff ℝ 1 (d.sectionVelocity velField))
    (na : 0 ≤ A) (vel : ∀ z, |d.sectionVelocity velField z| ≤ A)
    (c : Gate χ) {I : Set ℝ} (m : MeasurableSet I) (supp : ∀ x ∉ I, χ x = 0)
    (a : Mask ψ g) (b : Mask φ g) (sep : ∀ x, ψ x + φ x ≤ 1)
    (mg : Measurable g) (nk : 0 ≤ K) (bound : SectionBound S T U Z)
    (law : ∀ i ∈ S, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (sf : ∀ i ∈ S, SFinite ((T i).withEnds (U i) (μ i))) (h : ℝ) :
    gainSum S T U χ ψ h + gainSum S T U χ φ (-h) ≤ ENNReal.ofReal |h| *
      ((∑ i ∈ S, (T i).physicalMass (U i) (μ i) (zone d I)) +
        residual Z K A (d.sectionVelocity velField) ψ φ g) := by
  have e := p.errors hv na vel c b mg nk bound (-h)
  rw [abs_neg] at e
  rw [gainSum,gainSum,← Finset.sum_add_distrib,mul_add,residual,mul_add,Finset.mul_sum]
  apply le_trans _ (add_le_add le_rfl
    (add_le_add (p.errors hv na vel c a mg nk bound h) e))
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let := sf i hi
  have k := (p.data i hi).two_masks c.toCut m supp a b sep mg (law i hi) h
  rw [p.axis i hi] at k
  exact k

end SquarePacking.WastedSpace.SharpWaste.Spans
