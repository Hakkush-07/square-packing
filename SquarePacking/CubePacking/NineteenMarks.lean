module

public import SquarePacking.CubePacking.NineteenSections
public import SquarePacking.CubePacking.Normalization
public import SquarePacking.CubePacking.Deficiency

/-! # The 43 weighted marks for nineteen cubes

Coordinates are centred on the container and expressed in tenths. The origin
and the twelve edge midpoints have weight two. The six face centres and
twenty-four shifted vertices have weight one.
-/

@[expose] public section
noncomputable section

open Set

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
def tileWeight (q : UnitCube) : ℕ := by
  classical exact ∑ m : Mark, if point m ∈ q.closedTile then codeWeight m.val else 0

/-- The remaining geometric assertion is that every tile in the side-three
container contains weight at least three. The count then gives every side in
the interval from nineteen to twenty-seven. -/
theorem minimumSide_eq_three_of_mark_cover
    (cover : ∀ q : UnitCube, q.closedTile ⊆ container 3 → 3 ≤ tileWeight q)
    {n : ℕ} (hlo : 19 ≤ n) (hhi : n ≤ 27) : minimumSide n = 3 := by
  classical
  apply (minimumSide_eq_integer_iff (k := 3) (by decide) hhi).mpr
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hlt⟩ :=
    minimumSide_lt_iff.mp (minimumSide_strictPackingNumber (k := 3) (by decide))
  obtain ⟨y, _, hy, Q, dis⟩ := Packing.exists_closed_disjoint P hx hlt
  have pay (i) : 3 ≤ tileWeight (Q.tile i) := cover _ ((Q.contained i).trans
    (Icc_subset_Icc le_rfl (fun _ => hy.le)))
  have single (m : Mark) : (∑ i, if point m ∈ (Q.tile i).closedTile then codeWeight m.val else 0)
      ≤ codeWeight m.val := by
    by_cases h : ∃ i, point m ∈ (Q.tile i).closedTile
    · obtain ⟨j, hj⟩ := h
      rw [Finset.sum_eq_single j, ite_eq_left hj]
      · intro i _ hij
        exact ite_eq_right (fun hi => Set.disjoint_left.mp (dis hij) hi hj)
      · simp
    · simp [not_exists.mp h]
  have count : strictPackingNumber 3 * 3 ≤ 56 := calc
    _ = ∑ _i : Fin (strictPackingNumber 3), 3 := by simp
    _ ≤ ∑ i, tileWeight (Q.tile i) := Finset.sum_le_sum fun i _ => pay i
    _ = ∑ m : Mark, ∑ i, if point m ∈ (Q.tile i).closedTile then codeWeight m.val else 0 := by
      unfold tileWeight
      rw [Finset.sum_comm]
    _ ≤ ∑ m : Mark, codeWeight m.val := Finset.sum_le_sum fun m _ => single m
    _ = _ := total_weight
  omega

end SquarePacking.CubePacking.Nineteen
