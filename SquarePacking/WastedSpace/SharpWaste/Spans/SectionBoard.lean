module

public import SquarePacking.WastedSpace.SharpWaste.Spans.TurnFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Use section coordinates for the short traces in either direction

The comparison packing always has the transverse coordinate first.
For the horizontal flow its second coordinate is reversed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {n : ℕ} {L δ R M α e a b k : ℝ} {z : Point} {P : Packing (Fin n) L L}

def sectionBoard (P : Packing (Fin n) L L) : TransportDirection → Packing (Fin n) L L
  | .vertical => P
  | .horizontal => Quarter.packing P

def coords (L : ℝ) : TransportDirection → Point → Point
  | .vertical => id
  | .horizontal => fun z => (z.1,L - z.2)

def reading {ι : Type} (tile : ι → UnitSquare) (δ : ℝ) : TransportDirection → Point → ℝ
  | .vertical => signedField tile δ
  | .horizontal => fun z => -signedField tile δ z.swap

def TraceFit (P : Packing (Fin n) L L) (d : TransportDirection) (δ R α e : ℝ) (z : Point) :=
  ShortFit (sectionBoard P d).pinwheelCompletion δ R α e (coords L d z)

def transverseFlat (P : Packing (Fin n) L L) (d : TransportDirection) (M e α : ℝ) (z : Point) :=
  horizontalFlat (sectionBoard P d).pinwheelCompletion M e α (coords L d z)

theorem coords_volume (L : ℝ) (d : TransportDirection) :
    MeasurePreserving (coords L d) volume volume := by
  cases d with
  | vertical => exact MeasurePreserving.id _
  | horizontal =>
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((volume : Measure ℝ).measurePreserving_sub_left L)

theorem coords_box (d : TransportDirection) (L : ℝ) (p : Point) :
    coords L d ⁻¹' box (coords L d p) R = box p R := by
  cases d with
  | vertical => rfl
  | horizontal =>
    ext x
    rw [mem_preimage,mem_box_iff,mem_box_iff]
    change |x.1 - p.1| ≤ R ∧ |L - x.2 - (L - p.2)| ≤ R ↔ _
    rw [show L - x.2 - (L - p.2) = -(x.2 - p.2) by ring,abs_neg]

theorem coords_board (d : TransportDirection) (hz : z ∈ rect L L) : coords L d z ∈ rect L L := by
  cases d with
  | vertical => exact hz
  | horizontal => exact ⟨hz.1,sub_nonneg.mpr hz.2.2,sub_le_self _ hz.2.1⟩

theorem coords_cap (P : Packing (Fin n) L L) (d : TransportDirection) (δ : ℝ) (z : Point) :
    capField (sectionBoard P d).pinwheelCompletion δ (coords L d z) =
      capField P.pinwheelCompletion δ (d.physical z) := by
  cases d with
  | vertical => rfl
  | horizontal => exact Quarter.cap P δ z.swap

theorem coords_flat (hl : 0 ≤ L) (d : TransportDirection)
    (h : phaseFlat P.pinwheelCompletion d M e α (d.physical z)) :
    phaseFlat (sectionBoard P d).pinwheelCompletion .vertical M e α (coords L d z) := by
  cases d with
  | vertical => exact h
  | horizontal => exact Quarter.flat (p := z.swap) hl h

theorem TraceFit.anchor {d : TransportDirection} {U : ℝ}
    (fit : TraceFit P d δ (3 * U) α e z)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (hz : z.1 ∈ Icc a b)
    (len : b - a ≤ 3 * U) (hi : ‖capField P.pinwheelCompletion δ (d.physical z)‖ ≤ k * e) :
    let s := reading P.pinwheelCompletion δ d z
    |s| ≤ k * e ∧ anchorTilt P.pinwheelCompletion δ d a b z.2 ≤ (b - a) * ((k + α) * e) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ (∫ x in Icc a b, sectionError
      (phaseSection P.pinwheelCompletion d z.2) c s x) ≤
        (1 + 12 * Real.pi) * α * e * (3 * U) ^ 2 := by
  cases d with
  | vertical =>
    obtain ⟨m,t,_,f⟩ := ShortFit.anchor fit (P.pinwheelCompletion_disjoint hl hl) hp hs hz len hi
    exact ⟨m,t,f⟩
  | horizontal => exact Quarter.trace (p := z.swap) hl hp hs hz len fit hi

end SquarePacking.WastedSpace.SharpWaste.Spans
