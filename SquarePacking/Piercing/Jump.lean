module

public import SquarePacking.Piercing.Jump.Corners

/-! # Piercing immediately above side 2 + 1/√2

The corner cubes require separate marks. The planar diamond needs one
additional mark. In three dimensions the six slab diamonds need at least
three more marks.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing

open HypercubePacking Jump Finset

variable {L : ℝ}

/-- Four corner squares and a central diamond require five distinct marks. -/
theorem five_le_card (hl : 2 + 1 / Real.sqrt 2 < L) (S : Finset (Point 2))
    (hit : ∀ q : UnitCube 2, q.closedTile ⊆ container 2 L → ∃ p ∈ S, p ∈ q.closedTile) :
    5 ≤ S.card := by
  have hL : 2 < L := lt_trans (lt_add_of_pos_right 2 radius_pos) hl
  obtain ⟨p, hp, _⟩ := diamond_hit hl S hit (by decide : (0 : Fin 2) ≠ 1) false
  have h := card_pos.mpr (show (outside L S).Nonempty from ⟨p, hp⟩)
  have hc := corners_add hL S hit
  omega

/-- An extra mark misses both outer slabs on some axis. The diamond in each
of those slabs requires another distinct mark, giving three beyond the eight corners. -/
theorem eleven_le_card (hl : 2 + 1 / Real.sqrt 2 < L) (S : Finset (Point 3))
    (hit : ∀ q : UnitCube 3, q.closedTile ⊆ container 3 L → ∃ p ∈ S, p ∈ q.closedTile) :
    11 ≤ S.card := by
  classical
  have hL : 2 < L := lt_trans (lt_add_of_pos_right 2 radius_pos) hl
  have cover (i : Fin 3) (b : Bool) : ∃ p ∈ outside L S, slab L b (p i) := by
    have axes : ∀ i : Fin 3, ∃ x y : Fin 3, x ≠ y ∧ i ≠ x ∧ i ≠ y := by decide +kernel
    obtain ⟨x, y, ne, hi, hj⟩ := axes i
    obtain ⟨p, hp, ht⟩ := diamond_hit hl S hit ne b
    exact ⟨p, hp, ht i hi hj⟩
  obtain ⟨p, hp, _⟩ := cover 0 false
  obtain ⟨i, hi⟩ := not_forall.mp (mem_outside.mp hp).2
  obtain ⟨q, hq, hq'⟩ := cover i false
  obtain ⟨r, hr, hr'⟩ := cover i true
  have hpq : p ≠ q := fun h => hi (h.symm ▸ (slab_bounds hL hq').2)
  have hpr : p ≠ r := fun h => hi (h.symm ▸ (slab_bounds hL hr').2)
  have hqr : q ≠ r := fun h => Bool.false_ne_true (slab_unique hL hq' (h.symm ▸ hr'))
  have ha : 3 ≤ (outside L S).card := by
    have sub : ({p, q, r} : Finset (Point 3)) ⊆ outside L S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    simpa [hpq, hpr, hqr] using card_le_card sub
  have hc := corners_add hL S hit
  omega

end SquarePacking.Piercing
