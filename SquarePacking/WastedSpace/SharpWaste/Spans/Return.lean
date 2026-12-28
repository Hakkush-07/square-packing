module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single return estimate on the original selected family

Here h may have either sign. With the two masks supplied by
opposite_masks, changing the span reverses both displacements.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ}
    {χ ψ g : ℝ → ℝ} {K : ℝ}
variable {α : Type*} {S : Finset α} {T : α → Tube tile δ} {U : α → Work}
    {d : TransportDirection} {v : Point → ℝ} {A : ℝ}
variable {u : ℝ} {F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) u}
variable [Fintype α] {long : α → Bool} {L m ε W k e ρ η κ Z : ℝ} {μ : α → Measure ℝ}

def comparisonField (T : α → Tube tile δ) (U : α → Work) (long : α → Bool)
    (d : TransportDirection) :=
  field (shortSet T long d) T U

theorem signed_return
    (dis : Parallel T) (ready : ∀ i, ∃ B H, (T i).Ready (U i) ρ η κ B H)
    (fin : ∀ i, (T i).total (U i) ≠ ∞)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (nk : 0 ≤ k) (ne : 0 < e)
    (sel : Selection T U long L m ε W k e)
    (law : ∀ i, TimeMeasure ((T i).value (U i)) (U i).first (U i).last (μ i))
    (bound : SectionBound (shortSet T long d) T U Z)
    (F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) u)
    (c : Gate χ) {I : Set ℝ} (mi : MeasurableSet I) (supp : ∀ x ∉ I, χ x = 0)
    {φ : ℝ → ℝ} (a : Mask ψ g) (b : Mask φ g) (sep : ∀ t, ψ t + φ t ≤ 1)
    (mg : Measurable g) (h : ℝ) :
    let V := comparisonField T U long d
    tested V F χ ψ h + tested V F χ φ (-h) ≤ ENNReal.ofReal |h| *
      (movingMeasure T U long μ d (zone d I) +
        residual Z (2 * k * e) (2 * δ) (d.sectionVelocity (capVelocity tile δ)) ψ φ g) := by
  obtain ⟨_,_,flow⟩ := packing_flow
  have cv := (flow tile hd hp hs d).1
  have p := short_pieces dis ready hd hp hs nk ne sel d
  have key := p.opposite cv (by positivity) (flow_speed hd hp hs d) c mi supp a b sep mg
    (by positivity) bound (fun i _ => law i) (fun i _ => selected_finite ready fin law i) h
  rw [short_mass] at key
  exact (add_le_add (p.tested_le cv c.toCut a h) (p.tested_le cv c.toCut b (-h))).trans key

end SquarePacking.WastedSpace.SharpWaste.Spans
