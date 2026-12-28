module

public import SquarePacking.WastedSpace.FourAngles.Slots
import Mathlib.Tactic.Linarith

/-! # Packing an ordinary layer between two affine cuts -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

/-- Scalar conditions on the row and column endpoints. Each test is
restricted to nonempty rows or columns, including the last partial ones. -/
structure Bounds (W σ' M : ℝ) : Prop where
  slope : σ' ∈ Icc 0 f.s
  clear : l.RowClearance W
  rows : ∀ i < l.b, l.omitted i < f.m → l.rowTop σ' i ≤ M
  sides : ∀ j < f.m, l.first j < l.b → l.columnWidth j ≤ W
  tops : ∀ j < f.m, l.first j < l.b → l.columnTop W σ' j ≤ M

def region (W σ' M : ℝ) : Set Point :=
  {z | 0 < z.1 ∧ f.X z < W ∧ 0 < l.Y z ∧ z.2 - σ' * z.1 < M}

variable {W σ' M : ℝ}

theorem tile_inside (h : l.Bounds W σ' M) {i j : ℕ} (hi : i < l.b) (hj : j < f.m) :
    (l.tile W i j).openTile ⊆ l.region W σ' M := by
  intro z hz
  unfold tile at hz
  split at hz
  · rename_i removed
    have first := l.omitted_iff.mp removed
    have active := first.trans_lt hi
    obtain ⟨xp,edge⟩ := l.column_edges (h.sides j hj active) hz
    have foot : 0 < l.base j :=
      add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) l.pitch_pos.le)
        (by linarith [f.ht])
    have det : 0 < 1 - f.t * σ' := by
      linarith [f.small, mul_le_of_le_one_right f.ht.le
        (show σ' ≤ 1 by linarith [h.slope.2, f.shi, f.psmall])]
    exact ⟨xp, edge, foot.trans (l.column_above hz),
      (l.column_below h.slope.1 det (by omega) hz).trans_le (h.tops j hj active)⟩
  · have active : l.omitted i < f.m := by omega
    have slot : l.omitted i + (j - l.omitted i) < f.m := by omega
    obtain ⟨xp,_,edge⟩ := l.row_edges slot hz
    have reserve_nn : 0 ≤ l.reserve i := by
      unfold reserve
      split
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans f.Dlo)
    exact ⟨(Nat.cast_nonneg _).trans_lt xp,
      by linarith only [edge, h.clear i hi active, reserve_nn],
      (mul_nonneg (Nat.cast_nonneg _) l.pitch_pos.le).trans_lt (l.row_height hz).1,
      (l.row_below σ' slot hz).trans_le (h.rows i hi active)⟩

/-- One tile per slot, with the same set of angles on both sides of a pair. -/
theorem fits (h : l.Bounds W σ' M) :
    Fits (angles f : Set ℝ) (l.region W σ' M) (f.m * (l.b : ℝ)) := by
  apply Fits.of_family (fun a : Fin l.b × Fin f.m => l.tile W a.1 a.2)
  · simp [mul_comm]
  · exact fun a => l.tile_angle W a.1 a.2
  · exact fun a => l.tile_inside h a.1.isLt a.2.isLt
  · intro a b z ha hb
    obtain ⟨e,g⟩ := l.tile_unique h.clear a.1.isLt a.2.isLt b.1.isLt b.2.isLt ha hb
    exact Prod.ext (Fin.ext e) (Fin.ext g)

end Layer

end SquarePacking.WastedSpace.FourAngles
