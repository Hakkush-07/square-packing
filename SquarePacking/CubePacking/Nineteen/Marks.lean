module

public import SquarePacking.CubePacking.SideThree.Bounds
public import SquarePacking.Piercing.Finite
import Mathlib.Tactic.FinCases

/-! # The 43 weighted marks for nineteen cubes

Coordinates are centred on the container and expressed in tenths. The origin
and the twelve edge midpoints have weight two. The six face centres and
twenty-four shifted vertices have weight one.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.CubePacking.Nineteen

def tenths (i : Fin 5) : ℤ := ![-6, -5, 0, 5, 6] i

/-- A zero weight excludes the coordinate triple from the marked set. -/
def codeWeight (v : Fin 3 → Fin 5) : ℕ :=
  let sixes := ∑ i, if v i = 0 ∨ v i = 4 then 1 else 0
  let fives := ∑ i, if v i = 1 ∨ v i = 3 then 1 else 0
  match (sixes, fives) with
  | (0, 0) | (0, 2) => 2
  | (0, 1) | (2, 1) => 1
  | _ => 0

abbrev Mark := {v : Fin 3 → Fin 5 // codeWeight v ≠ 0}

def point (m : Mark) : Point3 := fun i => 3 / 2 + (tenths (m.val i) : ℝ) / 10

theorem point_injective : Function.Injective point := by
  have inj : Function.Injective tenths := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [tenths]
  intro m n h
  apply Subtype.ext
  funext i
  apply inj
  have e := congrFun h i
  change 3 / 2 + (tenths (m.val i) : ℝ) / 10 = 3 / 2 + (tenths (n.val i) : ℝ) / 10 at e
  exact_mod_cast (show (tenths (m.val i) : ℝ) = tenths (n.val i) by linarith)

theorem mark_count : Fintype.card Mark = 43 := by decide +kernel

theorem total_weight : ∑ m : Mark, codeWeight m.val = 56 := by decide +kernel

/-- Sum the weights of the closed marks lying inside a tile. -/
def tileWeight (q : UnitCube) : ℕ :=
  Piercing.tileWeight point (fun m => codeWeight m.val) q

/-- A weight of at least three on each tile implies the entire interval.
The required covering inequality is proved in Nineteen.lean. -/
theorem minimumSide_eq_three_of_mark_cover
    (cover : ∀ q : UnitCube, q.closedTile ⊆ container 3 → 3 ≤ tileWeight q)
    {n : ℕ} (hlo : 19 ≤ n) (hhi : n ≤ 27) : minimumSide n = 3 := by
  apply SideThree.of_no_packing hhi
  intro x P hx hlt
  have count := Piercing.card_mul_le_of_weighted_cover P hx hlt point
    (fun m => codeWeight m.val) (m := 3) cover
  rw [Fintype.card_fin, total_weight] at count
  omega

end SquarePacking.CubePacking.Nineteen
