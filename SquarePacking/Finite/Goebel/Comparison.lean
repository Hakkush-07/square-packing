module

public import SquarePacking.Finite.Goebel.Families
public import SquarePacking.Finite.Goebel.Upper
import Mathlib.Tactic.Linarith

/-! # Replacing Göbel packings from side 100 onward

The common excess estimate gives a strict improvement for every
family, including all its upright extensions. Standard strips also
admit a fixed fractional part of 13/20. For that comparison we use
the integrality of the number of squares actually placed.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel

open Real WastedSpace.Staircase WastedSpace.CompressionAngles

/-- An upright grid and at most one other orientation suffice for every
Göbel packing of side at least 100, including its upright extensions. -/
theorem Family.replacement {L : ℝ} {n : ℕ} (h : Family L n) (large : 100 ≤ L) :
    ∃ T β : ℝ, 0 ≤ T ∧ T < L ∧ Fits {0, β} (box T T) n := by
  let m := ⌊L⌋₊
  rcases le_or_gt n (m ^ 2) with few | many
  · have lt : (m : ℝ) < L := lt_of_le_of_ne (Nat.floor_le h.excess.1) (h.irrational.ne_nat m).symm
    exact ⟨m, 0, Nat.cast_nonneg _, lt,
      (Fits.grid (by simp) m m).lower (by rw [sq] at few; exact_mod_cast few)⟩
  have big : 100 ≤ (m : ℝ) := by
    exact_mod_cast (show 100 ≤ m from Nat.le_floor (by simpa using large))
  obtain ⟨lo, count⟩ := h.excess.2 many
  have hi : L - m < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  obtain ⟨y, β, pos, lt, fit⟩ := Bands.improve_fits big lo hi count
  rw [add_sub_cancel] at fit
  exact ⟨m + y, β, by linarith, by linarith, fit⟩

theorem Family.improve {L : ℝ} {n : ℕ} (h : Family L n) (large : 100 ≤ L) :
    side 2 n < L := by
  obtain ⟨T, β, pos, lt, fit⟩ := h.replacement large
  exact (fit_side pos fit).trans_lt lt

private theorem round_count {A U} {b : ℝ} {n : ℕ} (fit : Fits A U b)
    (enough : (n : ℝ) - 1 < b) : Fits A U n := by
  obtain ⟨k, f, count, ang, inside, disj, supply⟩ := fit
  have lt : n < k + 1 := by exact_mod_cast (show (n : ℝ) < k + 1 by linarith)
  exact ⟨k, f, by exact_mod_cast Nat.le_of_lt_succ lt, ang, inside, disj, supply⟩

/-- Realising a count strictly above Nₘ - 1 gives at least Nₘ tiles.
No finite certificates enter this bound. -/
theorem standard_large {m : ℕ} (hm : 100 ≤ m) :
    side 2 (stripCount m) ≤ m + 13 / 20 := by
  have big : 100 ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨c, s, cp, sp, -, unit, height, gain⟩ := Bands.standard big
  have fit := Bands.fifteen big cp sp unit height
  apply fit_side (by positivity) (round_count fit ?_)
  exact (stripCount_sub_one (show 2 ≤ m by omega)).trans_lt (add_lt_add_right gain _)

end SquarePacking.Goebel
