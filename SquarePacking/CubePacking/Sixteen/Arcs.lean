module

public import SquarePacking.CubePacking.Sixteen.Charges

/-! # Joining the two quadratic arcs in the physical board -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen
open Finset

/-- Vectors from the centre of the board to the centres of three
mutually perpendicular faces. In local coordinates the tile owns the
first face and its midpoint on the second. It passes to the third. -/
structure ArcFrame where
  normal : Point3
  across : Point3
  forward : Point3

namespace ArcFrame

def bend (u : ℝ) := 51 / 100 * u ^ 2

def outgoing (a : ArcFrame) (u : ℝ) : Point3 := fun j =>
  3 / 2 + (1 - 2 * bend u) * a.normal j + (1 - 2 * u) * a.forward j

def incoming (a : ArcFrame) (u : ℝ) : Point3 := fun j =>
  3 / 2 + (1 - 2 * u) * a.normal j + (1 - 2 * bend u) * a.across j

def follows (a b : ArcFrame) : Prop :=
  a.forward = b.normal ∧ a.normal = b.across

theorem join {a b : ArcFrame} (h : a.follows b) (u : ℝ) :
    a.outgoing u = b.incoming u := by
  funext j
  simp only [outgoing, incoming, h.1, h.2]
  ring

/-- The external projection tests bound the outgoing point and a
closed initial portion of the incoming curve in the tile's own axes. -/
def bounds (a : ArcFrame) (tile : UnitCube) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) (13 / 50),
    (∀ j, |tile.coord (a.outgoing t) j| ≤ 1 / 2) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ j, |tile.coord (a.incoming u) j| ≤ 1 / 2

end ArcFrame

/-- Every participant passes to a different participant. A choice of
one exit per tile suffices even when there are several possibilities. -/
structure Transfers (q : Tiles) where
  passing : Finset (Fin 16)
  active : passing.Nonempty
  frame : Fin 16 → ArcFrame
  relay : ∀ i ∈ passing, ∃ j ∈ passing, i ≠ j ∧ (frame i).follows (frame j)
  bounds : ∀ i ∈ passing, (frame i).bounds (q i)

theorem Transfers.impossible {q} (P : Position q) (T : Transfers q) : False := by
  choose! next hn different follows using T.relay
  apply no_cycle P T.passing T.active next (fun i hi => ⟨hn i hi, different i hi⟩)
    (fun i => (T.frame i).outgoing) (fun i => (T.frame i).incoming)
    (fun i hi t _ => ArcFrame.join (follows i hi) t)
  intro i hi
  obtain ⟨t, ht, leaves, enters⟩ := T.bounds i hi
  exact ⟨t, ht, UnitCube.mem_closedTile.mpr leaves,
    fun u hu => UnitCube.mem_closedTile.mpr (enters u hu)⟩

end SquarePacking.CubePacking.Sixteen
