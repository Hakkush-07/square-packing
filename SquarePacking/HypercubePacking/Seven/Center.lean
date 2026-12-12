module

public import SquarePacking.HypercubePacking.Seven.Induction
public import SquarePacking.HypercubePacking.Deficiency
import SquarePacking.HypercubePacking.CenterCriterion
import SquarePacking.Piercing.Finite

/-! # A single piercing point for the side-two container

A column estimate bounds one intrinsic coordinate of the container centre.
Since that centre pierces every closed tile, a strictly smaller container
can hold at most one cube.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.HypercubePacking.Seven

/-- Every unit cube inside the side-two container contains the container centre. -/
theorem center_mem (small : SmallCase) {d : ℕ} (hd : d ≤ 7) (q : UnitCube d)
    (hq : q.closedTile ⊆ container d 2) : (fun _ => 1) ∈ q.closedTile := by
  apply UnitCube.mem_closedTile.mpr
  intro j
  have h := score_bound small hd (U := q.heightRow) q.heightRows_inner (q.width_le_side hq) j
  simpa using q.abs_coord_center_of_column hq j h

/-- From two cubes through the full grid, the minimum side is exactly two. -/
theorem minimumSide_eq_two (small : SmallCase) {d n : ℕ} [NeZero d] (hd : d ≤ 7)
    (hn : 2 ≤ n) (hn' : n ≤ 2 ^ d) : minimumSide d n = 2 := by
  refine le_antisymm (by simpa using (minimumSide_mono hn').trans_eq (minimumSide_pow 2)) ?_
  by_contra! h
  obtain ⟨x, ⟨hx, ⟨P⟩⟩, hlt⟩ := minimumSide_lt_iff.mp h
  have hc := Piercing.card_le_of_piercing P hx hlt (fun _ : Unit => fun _ => 1)
    (fun q hq => ⟨(), center_mem small hd q hq⟩)
  simp only [Fintype.card_fin, Fintype.card_unit] at hc
  omega

end SquarePacking.HypercubePacking.Seven
