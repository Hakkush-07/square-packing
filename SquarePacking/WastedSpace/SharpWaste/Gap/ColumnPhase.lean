module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ColumnChoice

/-! # Uniform phase error on a clean column -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Fourier

variable {ι : Type*} {q : ι → UnitSquare} {H : Finset ι} {l u x : ℝ}

def CleanColumn (q : ι → UnitSquare) (H : Finset ι) (l u x : ℝ) :=
  ∀ z ∈ Icc l u, ∀ i, (x, z) ∈ (q i).openTile → i ∈ H

def columnLoss (q : ι → UnitSquare) (l u x : ℝ) :=
  2 * Real.pi * (volume (edgeHoles q (fun z => (x,z)) l u)).toReal

/-- A vertical segment can be viewed as a rectangle of width zero.
The discrepancy uses only the holes between the two heights. -/
theorem CleanColumn.compare (clean : CleanColumn q H l u x)
    (dis : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    (high : ∀ i ∈ H, (q i).angle = 0)
    {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (ab : a ≤ b)
    {i j : ι} (hi : (x, a) ∈ (q i).openTile) (hj : (x, b) ∈ (q j).openTile) :
    ‖yPhase (q j) - yPhase (q i)‖ ≤ columnLoss q l u x := by
  have cover := Icc_subset_Icc ha.1 hb.2
  have frame : CleanFrame q H x x a b := by
    refine ⟨le_rfl,ab,dis,high,?_⟩
    rintro ⟨s,t⟩ ⟨⟨hs,ht⟩,_⟩ k hk
    have eq : s = x := le_antisymm hs.2 hs.1
    subst s
    exact clean t (cover ht) k hk
  rw [← frame.column_phase (.inl rfl) hi hj]
  apply (hole_length (a := a) (b := b) sdiff_subset).trans
  have fin : volume (edgeHoles q (fun z => (x,z)) l u) < ∞ :=
    (measure_mono (show edgeHoles q (fun z => (x,z)) l u ⊆ Icc l u from
      sdiff_subset)).trans_lt measure_Icc_lt_top
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono fin.ne (measure_mono (sdiff_subset_sdiff_left cover))) (by positivity)

def ColumnControl (q : ι → UnitSquare) (H : Finset ι) (l u : ℝ) (β : ℝ → ℂ) :=
  Measurable β ∧ (∀ x, ‖β x‖ = 1) ∧
    ∀ x, CleanColumn q H l u x → ∀ y ∈ Icc l u, ∀ i, (x, y) ∈ (q i).openTile →
      ‖yPhase (q i) - β x‖ ≤ columnLoss q l u x

/-- One measurable choice for every height in every clean column,
including columns with disconnected high material. -/
theorem column_control (q : ι → UnitSquare) (H : Finset ι) (l u : ℝ)
    (dis : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    (high : ∀ i ∈ H, (q i).angle = 0) : ∃ β, ColumnControl q H l u β := by
  obtain ⟨β,mβ,unit,get⟩ := choose_column q H l u
  refine ⟨β,mβ,unit,?_⟩
  intro x clean y hy i hi
  obtain ⟨j,_,⟨z,hz,hj⟩,eq⟩ := get x ⟨i,clean y hy i hi,y,hy,hi⟩
  rw [eq]
  rcases le_total z y with h|h
  · exact clean.compare dis high hz hy h hj hi
  rw [norm_sub_rev]
  exact clean.compare dis high hy hz h hi hj

end SquarePacking.WastedSpace.SharpWaste.Gap
