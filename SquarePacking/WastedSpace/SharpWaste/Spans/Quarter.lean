module

public import SquarePacking.WastedSpace.SharpWaste.TurnKernel
public import SquarePacking.Geometry.RealExteriorGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A clockwise quarter turn of the board and the completed tiling

Turning by a whole tile period keeps the angle representative, including
at the cut in the principal branch. The exterior quadrants cycle.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

namespace Quarter

def tile (L : ℝ) (q : UnitSquare) : UnitSquare := ⟨boardTurn L q.center,q.angle⟩

variable {L : ℝ} {q : UnitSquare} {p : Point}

theorem coord (L : ℝ) (q : UnitSquare) (p : Point) :
    (tile L q).coord (boardTurn L p) = ((q.coord p).2,-(q.coord p).1) := by
  ext <;> simp [tile,boardTurn,UnitSquare.coord] <;> ring

@[simp] theorem contains_closed : boardTurn L p ∈ (tile L q).closedTile ↔ p ∈ q.closedTile := by
  simp only [UnitSquare.closedTile,mem_preimage,coord,mem_prod,mem_Icc]
  constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

@[simp] theorem contains_open : boardTurn L p ∈ (tile L q).openTile ↔ p ∈ q.openTile := by
  simp only [UnitSquare.openTile,mem_preimage,coord,mem_prod,mem_Ioo]
  constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

@[simp] theorem board : boardTurn L p ∈ rect L L ↔ p ∈ rect L L := by
  change (0 ≤ p.2 ∧ p.2 ≤ L) ∧ 0 ≤ L - p.1 ∧ L - p.1 ≤ L ↔ _
  simp only [rect,mem_prod,mem_Icc]
  constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

variable {ι : Type} (P : Packing ι L L)

def packing : Packing ι L L where
  tile i := tile L (P.tile i)
  contained i := by
    intro x hx
    obtain ⟨p,rfl⟩ := (boardTurn L).surjective x
    exact board.mpr (P.contained i (contains_closed.mp hx))
  disjoint i j ne := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,rfl⟩ := (boardTurn L).surjective x
    exact disjoint_left.mp (P.disjoint ne) (contains_open.mp hx) (contains_open.mp hy)

open ExteriorQuadrant

def cycle : ExteriorQuadrant ≃ ExteriorQuadrant where
  toFun
    | .bottom => .left
    | .right => .bottom
    | .top => .right
    | .left => .top
  invFun
    | .bottom => .right
    | .right => .top
    | .top => .left
    | .left => .bottom
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

abbrev Idx (ι : Type) := ι ⊕ (ExteriorQuadrant × (ℕ × ℕ))

def perm (ι : Type) : Idx ι ≃ Idx ι :=
  Equiv.sumCongr (Equiv.refl ι) (Equiv.prodCongr cycle (Equiv.prodComm _ _))

theorem completion (i : Idx ι) :
    (packing P).pinwheelCompletion (perm ι i) = tile L (P.pinwheelCompletion i) := by
  rcases i with i | ⟨g,a,b⟩
  · rfl
  change (cycle g).cell L L (b,a) = tile L (g.cell L L (a,b))
  cases g <;> simp [cell,cycle,gridSquare,gridIndex,rayIndex,positiveAxes,
    UnitSquare.translate,anchor,tile,boardTurn,Prod.mk_add_mk] <;> ring

end Quarter

end SquarePacking.WastedSpace.SharpWaste.Spans
