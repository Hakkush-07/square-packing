module

public import SquarePacking.WastedSpace.SharpWaste.Spans.SectionBoard
public import SquarePacking.WastedSpace.SharpWaste.Spans.LineRate
public import SquarePacking.WastedSpace.SharpWaste.StraightRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Phase increments across a selected row or column

A clockwise turn preserves the longitudinal coordinate of the
transverse comparison. It reverses the sign of its displacement.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

namespace Quarter

theorem turned_cross {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L) (p : Point) :
    horizontalCharacter (packing P).pinwheelCompletion (boardTurn L p) =
      verticalCharacter P.pinwheelCompletion p := by
  let Q := packing P
  let f := fun i => (Q.pinwheelCompletion i).canonical.swapAxes
  let g := UnitSquare.canonical ∘ P.pinwheelCompletion
  have mf (i) : (boardTurn L p).swap ∈ (f (perm _ i)).openTile ↔
      p ∈ (P.pinwheelCompletion i).openTile := by
    simp [f,Q,completion]
  have mg (i) : p ∈ (g i).openTile ↔ p ∈ (P.pinwheelCompletion i).openTile := by
    simp [g]
  change axialPhase f _ = axialPhase g _
  by_cases h : ∃ i, p ∈ (P.pinwheelCompletion i).openTile
  · obtain ⟨i,hi⟩ := h
    rw [axialPhase_interior (tile := f)
        (sections_disjoint (Q.pinwheelCompletion_disjoint hl hl) .horizontal)
      ((mf i).mpr hi),axialPhase_interior (tile := g)
        (sections_disjoint (P.pinwheelCompletion_disjoint hl hl) .vertical) ((mg i).mpr hi)]
    have eq : f (perm _ i) = (tile L (g i)).swapAxes := by
      simp only [f,Q,completion]
      rfl
    change gridPhase ((f (perm _ i)).verticalLift (boardTurn L p).swap) =
      gridPhase ((g i).verticalLift p)
    rw [eq,UnitSquare.verticalLift,UnitSquare.coord_swapAxes,Prod.swap_swap,coord]
    rfl
  have a (i) : tileForward (f i) (boardTurn L p).swap = 0 := by
    obtain ⟨j,rfl⟩ := (perm (Fin n)).surjective i
    exact indicator_of_notMem (mt (mf j).mp (not_exists.mp h j)) _
  have b (i) : tileForward (g i) p = 0 :=
    indicator_of_notMem (mt (mg i).mp (not_exists.mp h i)) _
  simp only [axialPhase,a,b,tsum_zero,sub_zero]
  rfl

end Quarter

def crossPhase {ι : Type} (tile : ι → UnitSquare) (d : TransportDirection) (y t : ℝ) :=
  character tile (across d) (d.physical (y,t))

def orient (d : TransportDirection) (s : ℝ) :=
  match d with
  | .vertical => s
  | .horizontal => -s

def crossError {ι : Type} (tile : ι → UnitSquare) (δ : ℝ)
    (d : TransportDirection) (y t s : ℝ) :=
  ‖crossPhase tile d y (t + s) - crossPhase tile d y t *
    gridPhase (-(orient d s) * traceLine tile δ d y t)‖

theorem coords_error {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    (hl : 0 ≤ L) (δ : ℝ) (d : TransportDirection) (y t s : ℝ) :
    crossError P.pinwheelCompletion δ d y t s =
      shiftResidual (horizontalCharacter (sectionBoard P d).pinwheelCompletion)
        (orient d s) (signedField (sectionBoard P d).pinwheelCompletion δ) (coords L d (y,t)) := by
  cases d with
  | vertical =>
    rw [shiftResidual,show coords L .vertical (y,t) + (0,orient .vertical s) =
      (y,t+s) by simp [coords,orient]]
    rfl
  | horizontal =>
    have e : coords L .horizontal (y,t) + (0,orient .horizontal s) =
        boardTurn L (t+s,y) := by
      ext <;> simp [coords,orient,boardTurn]; ring
    rw [shiftResidual,e,show coords L .horizontal (y,t) = boardTurn L (t,y) from rfl,
      sectionBoard,Quarter.turned_cross P hl,Quarter.turned_cross P hl,Quarter.signed]
    rfl

end SquarePacking.WastedSpace.SharpWaste.Spans
