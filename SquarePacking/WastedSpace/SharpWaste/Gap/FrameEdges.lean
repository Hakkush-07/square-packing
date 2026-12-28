module

public import SquarePacking.WastedSpace.SharpWaste.Gap.EdgeHoles

/-! # Phase errors on the four edges of the rectangle -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Fourier

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι} {a b j k x y : ℝ} {p r : ι}

theorem CleanFrame.row (f : CleanFrame q H a b j k) (hy : y = j ∨ y = k)
    (z) (hz : z ∈ Icc a b) (i) (hi : (z, y) ∈ (q i).openTile) : i ∈ H := by
  apply f.clean (z,y) _ i hi
  rcases hy with rfl|rfl
  · exact ⟨⟨hz,left_mem_Icc.mpr f.jk⟩,fun h => lt_irrefl _ h.2.1⟩
  exact ⟨⟨hz,right_mem_Icc.mpr f.jk⟩,fun h => lt_irrefl _ h.2.2⟩

theorem CleanFrame.column (f : CleanFrame q H a b j k) (hx : x = a ∨ x = b)
    (z) (hz : z ∈ Icc j k) (i) (hi : (x, z) ∈ (q i).openTile) : i ∈ H := by
  apply f.clean (x,z) _ i hi
  rcases hx with rfl|rfl
  · exact ⟨⟨left_mem_Icc.mpr f.ab,hz⟩,fun h => lt_irrefl _ h.1.1⟩
  exact ⟨⟨right_mem_Icc.mpr f.ab,hz⟩,fun h => lt_irrefl _ h.1.2⟩

theorem CleanFrame.row_phase (f : CleanFrame q H a b j k) (hy : y = j ∨ y = k)
    (left : (a, y) ∈ (q p).openTile) (right : (b, y) ∈ (q r).openTile) :
    chordMoment (edgeHoles q (fun t => (t, y)) a b) = xPhase (q r) - xPhase (q p) := by
  refine edge_moment f.ab f.dis (f.row hy) (fun i => (foot (q i)).1) ?_ left right
  intro i hi
  rw [f.box hi]
  by_cases h : y ∈ Ioo (foot (q i)).2 ((foot (q i)).2 + 1)
  · exact .inl (by ext; simp [h])
  exact .inr (by ext; simp [h])

theorem CleanFrame.column_phase (f : CleanFrame q H a b j k) (hx : x = a ∨ x = b)
    (bottom : (x, j) ∈ (q p).openTile) (top : (x, k) ∈ (q r).openTile) :
    chordMoment (edgeHoles q (fun t => (x, t)) j k) = yPhase (q r) - yPhase (q p) := by
  refine edge_moment f.jk f.dis (f.column hx) (fun i => (foot (q i)).2) ?_ bottom top
  intro i hi
  rw [f.box hi]
  by_cases h : x ∈ Ioo (foot (q i)).1 ((foot (q i)).1 + 1)
  · exact .inl (by ext; simp [h])
  exact .inr (by ext; simp [h])

def edgeLength (q : ι → UnitSquare) (a b j k : ℝ) :=
  (volume (edgeHoles q (fun t => (t,j)) a b)).toReal +
  (volume (edgeHoles q (fun t => (t,k)) a b)).toReal +
  (volume (edgeHoles q (fun t => (a,t)) j k)).toReal +
  (volume (edgeHoles q (fun t => (b,t)) j k)).toReal

end SquarePacking.WastedSpace.SharpWaste.Gap
