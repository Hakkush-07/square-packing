module

public import SquarePacking.Piercing.Transfer
import SquarePacking.HypercubePacking.WallFrame
import Mathlib.Tactic.Linarith

/-! # Piercing unit intervals

The integer marks 1 through m meet every closed unit interval in [0,m+1].
For interior hits one can pull the same marks back from a larger container.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing

open HypercubePacking

variable {L : ℝ}

/-- Round the interval centre to the nearest integer, using the last mark
when rounding up would leave the list. -/
private theorem integer_marks {m : ℕ} (hm : 1 ≤ m) (hL : L ≤ (m : ℝ) + 1) :
    closedNumber 1 L ≤ m := by
  let mark (i : Fin m) : HypercubePacking.Point 1 := fun _ => (i.val : ℝ) + 1
  rw [← Fintype.card_fin m]
  apply closedNumber_le_of_cover mark
  intro q hq
  have hu : |q.heightRow 0 0| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa using q.sum_sq_heightRow 0
  obtain ⟨hl, hr⟩ := q.height_center_bounds hq 0
  rw [Fin.sum_univ_one, hu] at hl hr
  let k := min m ⌊q.center 0 + 1 / 2⌋₊
  have h₁ : 1 ≤ k := le_min hm (Nat.le_floor (by push_cast; linarith))
  have h₂ : k ≤ m := min_le_left ..
  have ha : q.center 0 - 1 / 2 ≤ (k : ℝ) := by
    unfold k
    rw [Nat.cast_min]
    exact le_min (by linarith) (by linarith [Nat.lt_floor_add_one (q.center 0 + 1 / 2)])
  have hb : (k : ℝ) ≤ q.center 0 + 1 / 2 :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith))
  let i : Fin m := ⟨k - 1, by omega⟩
  have he : mark i 0 = (k : ℝ) := by
    change ((k - 1 : ℕ) : ℝ) + 1 = _
    rw [Nat.cast_sub h₁, Nat.cast_one, sub_add_cancel]
  refine ⟨i, UnitCube.mem_closedTile.mpr (Fin.forall_fin_one.mpr ?_)⟩
  rw [UnitCube.coord, q.frame_apply_eq_sum, Fin.sum_univ_one, abs_mul, hu, one_mul,
    Pi.sub_apply, he, abs_le]
  constructor <;> linarith

theorem closedNumber_one_dim (h : 1 < L) : closedNumber 1 L = ⌈L⌉₊ - 1 := by
  have hc : 1 < ⌈L⌉₊ := Nat.lt_ceil.mpr (by simpa using h)
  have he : ((⌈L⌉₊ - 1 : ℕ) : ℝ) = (⌈L⌉₊ : ℝ) - 1 := by rw [Nat.cast_sub hc.le, Nat.cast_one]
  refine le_antisymm (integer_marks (by omega) (by linarith [Nat.le_ceil L])) ?_
  simpa using grid_le_closedNumber 1 (L := L) (m := ⌈L⌉₊ - 1)
    (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ L)])

theorem interiorNumber_one_dim (h : 1 ≤ L) : interiorNumber 1 L = ⌊L⌋₊ := by
  refine le_antisymm ?_ ?_
  · exact (interiorNumber_le_closedNumber 1 (by linarith) (Nat.lt_floor_add_one L)).trans
      (integer_marks (Nat.le_floor (by simpa using h)) le_rfl)
  · simpa using (grid_le_interiorNumber 1 ⌊L⌋₊).trans
      (interiorNumber_mono 1 (Nat.floor_le (by linarith : 0 ≤ L)))

theorem closedNumber_one_one : closedNumber 1 1 = 1 := by
  exact le_antisymm (integer_marks le_rfl (by norm_num)) (one_le_closedNumber _ le_rfl)

end SquarePacking.Piercing
