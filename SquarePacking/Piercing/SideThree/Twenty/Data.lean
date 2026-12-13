module

public import SquarePacking.Piercing.Numbers

/-! # The twenty closed-tile piercing marks and the five remaining centre boxes

All coordinates in the replay table are integers in thousandths, relative
to the centre of the container. The library uses physical coordinates in [0,3]³.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.SideThree.Twenty

open HypercubePacking

def offset : Fin 20 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![-500, 0, 0], ![586, 0, 500],
    ![586, 0, -500], ![-172, 500, 610], ![500, 620, 0],
    ![-586, 500, 610], ![500, 500, 500], ![-172, 500, -610],
    ![500, -620, 0], ![-586, 500, -610], ![500, 500, -500],
    ![-172, -500, 610], ![-500, 620, 0], ![-586, -500, 610],
    ![500, -500, 500], ![-172, -500, -610], ![-500, -620, 0],
    ![-586, -500, -610], ![500, -500, -500]]

def mark (i : Fin 20) : Point 3 := fun j => 3 / 2 + (offset i j : ℝ) / 1000

theorem mark_injective : Function.Injective mark := by
  have codes : ∀ i j : Fin 20, offset i = offset j → i = j := by decide +kernel
  intro i j h
  apply codes i j
  funext k
  have hk := congrFun h k
  unfold mark at hk
  exact_mod_cast (show (offset i k : ℝ) = offset j k by linarith)

theorem mark_mem_container (i : Fin 20) : mark i ∈ container 3 3 := by
  have bounds : ∀ i j, -1500 ≤ offset i j ∧ offset i j ≤ 1500 := by decide +kernel
  have bound (j) : (-1500 : ℝ) ≤ offset i j ∧ (offset i j : ℝ) ≤ 1500 := by
    exact_mod_cast bounds i j
  constructor <;> intro j <;> dsimp [mark] <;> linarith [bound j]

inductive Region | A | B | C1 | D | C2
  deriving Repr, DecidableEq

/-- Lower and upper endpoints for x, |y|, |z| in the coordinate order of the diagram. -/
def Region.bounds : Region → Fin 3 → ℤ × ℤ
  | .A  => ![(-1000, -586), (0, 200), (300, 1000)]
  | .B  => ![(650, 1000), (0, 300), (0, 190)]
  | .C1 => ![(-145, 235), (435, 1000), (0, 380)]
  | .D  => ![(-149, 280), (0, 260), (435, 1000)]
  | .C2 => ![(110, 210), (710, 1000), (710, 1000)]

def Region.contains (r : Region) (p : Point 3) : Prop :=
  let coord : Point 3 := ![p 0 - 3 / 2, |p 1 - 3 / 2|, |p 2 - 3 / 2|]
  ∀ j, ((r.bounds j).1 : ℝ) ≤ 1000 * coord j ∧ 1000 * coord j ≤ (r.bounds j).2

/-- A missed tile has its centre in one of the five specified boxes after reflection. -/
def CenterReduction : Prop :=
  ∀ q : UnitCube 3, q.closedTile ⊆ container 3 3 → (∀ i, mark i ∉ q.closedTile) →
    ∃ r : Region, r.contains q.center

/-- The orientation tree for this centre box excludes a simultaneous miss of all marks. -/
def RegionCovered (r : Region) : Prop :=
  ∀ q : UnitCube 3, q.closedTile ⊆ container 3 3 → r.contains q.center →
    ∃ i, mark i ∈ q.closedTile

end SquarePacking.Piercing.SideThree.Twenty
