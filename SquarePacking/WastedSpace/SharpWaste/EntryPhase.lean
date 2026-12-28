module

public import SquarePacking.WastedSpace.SharpWaste.LabelBudget
public import SquarePacking.Transport.RealIncomingPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An integer incoming section

The background character equals one at an integer time. Thus a
whole incoming interval has a single value, even on grid edges.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem entry_phase {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    (d : TransportDirection) {s : ℝ} (hs : s ≤ 0) (hi : gridPhase s = 1)
    {y : ℝ} (hy : y ∈ Icc 0 L) :
    phaseSection P.pinwheelCompletion d s y = 1 := by
  let p := (y, s)
  let tile := P.pinwheelCompletion
  have hd := sections_disjoint (P.pinwheelCompletion_disjoint hl hl) d
  have cell (q : ExteriorQuadrant) (z : ℕ × ℕ)
      (h : d.physical p ∈ (q.cell L L z).closedTile)
      (eq : gridPhase (d.physical.symm (q.anchor L L)).2 = 1) :
      phaseSection tile d s y = 1 := by
    let i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)) := .inr (q, z)
    let Q := d.sectionTile ∘ tile
    have hm : p ∈ (Q i).closedTile := by
      unfold Q
      rw [Function.comp_apply, d.closedTile_sectionTile]
      exact h
    by_cases mem : p ∈ (Q i).openTile
    · exact (axialPhase_interior hd (i := i) mem).trans
        ((d.verticalPhase_translated_gridSquare _ _ p).trans eq)
    have miss (j) : p ∉ (Q j).openTile := by
      by_cases e : j = i
      · rwa [e]
      have sep : Disjoint (Q j).openTile (Q i).closedTile := by
        simpa [Q, tile] using (hd e).closure_right (Q j).isOpen_openTile
      exact fun hj => disjoint_left.mp sep hj hm
    change axialPhase Q p = 1
    simp only [axialPhase, tileForward, indicator_of_notMem (miss _), tsum_zero, sub_zero]
    exact hi
  cases d with
  | vertical =>
    obtain ⟨z, hz⟩ := ExteriorQuadrant.exists_bottom_cell L L (p := p) hy.2 hs
    exact cell .bottom z hz gridPhase_zero
  | horizontal =>
    obtain ⟨z, hz⟩ := ExteriorQuadrant.exists_left_cell L L (p := p.swap) hs hy.1
    exact cell .left z hz gridPhase_zero

end SquarePacking.WastedSpace.SharpWaste
