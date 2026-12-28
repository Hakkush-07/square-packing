module

public import SquarePacking.WastedSpace.ThreeAngles.Edges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Filling a layer and translating the origin -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (remaining)

namespace Layer

variable {F : Layout} (l : Layer F)

variable {W : ℝ} {i j r k : ℕ} {z : Point}

/-- Earlier rows are below the foot of the column. From its first index
onwards the column is in the space vacated by the omitted slots. -/
theorem row_column (clear : l.RowClearance W) (hi : i < l.b) (slot : l.omitted i + j < F.pos.m)
    (a : z ∈ (l.row i j).openTile) (b : z ∈ (l.column W r k).openTile) : False := by
  by_cases hr : r < l.omitted i
  · obtain ⟨x,_,edge⟩ := l.row_edges slot a
    have gap : (r : ℝ) + 1 ≤ l.omitted i := by exact_mod_cast hr
    cases side : l.left
    · obtain ⟨u,v,_,hU,_,_,hx,_,_⟩ := l.sloping_coords side b
      have avail := clear i hi (by omega)
      simp only [reserve, side, Bool.false_eq_true, ite_false] at avail
      have s : r + u < (l.omitted i : ℝ) := by linarith only [gap, hU]
      linarith only [hx, avail, edge, mul_lt_mul_of_pos_right s (zero_lt_one.trans_le F.neg.Dlo)]
    · obtain ⟨u,v,_,hU,_,_,hx,_⟩ := l.upright_coords side b
      rw [offset, ite_eq_left side] at x
      linarith only [gap, hx, x, hU]
  · have before : i < l.first r := lt_of_not_ge (mt l.omitted_iff.mpr hr)
    have gap : (i : ℝ) + 1 ≤ l.first r := by exact_mod_cast before
    have foot := l.column_above b
    unfold base at foot
    linarith only [(l.row_height a).2, foot, F.neg.ht,
      mul_le_mul_of_nonneg_right gap l.pitch_pos.le]

/-- Enumerate by the original b × m rectangle. Row i keeps its last
slots, and the others are reassigned to positions in the stacks. -/
def tile (W : ℝ) (i j : ℕ) :=
  if j < l.omitted i then l.column W j (i - l.first j) else l.row i (j - l.omitted i)

theorem tile_angle (W : ℝ) (i j : ℕ) : (l.tile W i j).angle ∈ angles F := by
  unfold tile
  split
  · unfold column
    split <;> simp [angles, tileAt]
  · exact l.angle_mem

theorem tile_unique (clear : l.RowClearance W) (hi : i < l.b) (hj : j < F.pos.m)
    (hk : k < l.b) (hr : r < F.pos.m) (a : z ∈ (l.tile W i j).openTile)
    (b : z ∈ (l.tile W k r).openTile) : i = k ∧ j = r := by
  unfold tile at a b
  split at a <;> split at b
  · rename_i jcol rcol
    obtain ⟨eq,eq'⟩ := l.column_unique a b
    subst r
    have i₀ := l.omitted_iff.mp jcol
    have k₀ := l.omitted_iff.mp rcol
    exact ⟨by omega, rfl⟩
  · exact (l.row_column clear hk (by omega) b a).elim
  · exact (l.row_column clear hi (by omega) a b).elim
  · obtain ⟨eq,eq'⟩ := l.row_unique a b
    subst k
    exact ⟨rfl, by omega⟩

end Layer

namespace Layer

variable {F : Layout} (l : Layer F)

/-- Scalar conditions on the row and column endpoints. Each test is
restricted to nonempty rows or columns, including the last partial ones. -/
structure Bounds (W σ' M : ℝ) : Prop where
  slope : σ' ∈ Icc 0 F.pos.s
  clear : l.RowClearance W
  rows : ∀ i < l.b, l.omitted i < F.pos.m → l.rowTop σ' i ≤ M
  sides : ∀ j < F.pos.m, l.first j < l.b → l.columnWidth j ≤ W
  tops : ∀ j < F.pos.m, l.first j < l.b → l.columnTop W σ' j ≤ M

def region (W σ' M : ℝ) : Set Point :=
  {z | 0 < z.1 ∧ F.neg.X z < W ∧ 0 < l.Y z ∧ z.2 - σ' * z.1 < M}

variable {W σ' M : ℝ}

theorem tile_inside (h : l.Bounds W σ' M) {i j : ℕ} (hi : i < l.b) (hj : j < F.pos.m) :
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
        (by linarith [F.neg.ht])
    have det : 0 < 1 - F.neg.t * σ' := by
      linarith [F.neg.small, mul_le_of_le_one_right F.neg.ht.le
        (show σ' ≤ 1 by linarith [h.slope.2, F.pos.shi, F.pos.psmall])]
    exact ⟨xp, edge, foot.trans (l.column_above hz),
      (l.column_below h.slope.1 det (by omega) hz).trans_le (h.tops j hj active)⟩
  · have active : l.omitted i < F.pos.m := by omega
    have slot : l.omitted i + (j - l.omitted i) < F.pos.m := by omega
    obtain ⟨xp,_,edge⟩ := l.row_edges slot hz
    have reserve_nn : 0 ≤ l.reserve i := by
      unfold reserve
      split
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans F.neg.Dlo)
    exact ⟨(Nat.cast_nonneg _).trans_lt xp,
      by linarith only [edge, h.clear i hi active, reserve_nn],
      (mul_nonneg (Nat.cast_nonneg _) l.pitch_pos.le).trans_lt (l.row_height hz).1,
      (l.row_below σ' slot hz).trans_le (h.rows i hi active)⟩

/-- One tile per slot, with the same set of angles on both sides of a pair. -/
theorem fits (h : l.Bounds W σ' M) :
    Fits (angles F : Set ℝ) (l.region W σ' M) (F.pos.m * (l.b : ℝ)) := by
  apply Fits.of_family (fun a : Fin l.b × Fin F.pos.m => l.tile W a.1 a.2)
  · simp [mul_comm]
  · exact fun a => l.tile_angle W a.1 a.2
  · exact fun a => l.tile_inside h a.1.isLt a.2.isLt
  · intro a b z ha hb
    obtain ⟨e,g⟩ := l.tile_unique h.clear a.1.isLt a.2.isLt b.1.isLt b.2.isLt ha hb
    exact Prod.ext (Fin.ext e) (Fin.ext g)

end Layer

namespace Layer

variable {F : Layout} (l : Layer F)

/-- Beyond twice the nominal width the side wall already lies above
both affine cuts. This avoids imposing any upper bound on the wall height. -/
theorem far {W x y : ℝ} (w : W ≤ 3 / 2 * F.pos.m) (hx : 2 * F.pos.m ≤ x)
    (hy : y ≤ 2 * F.pos.m + x / 8) : W ≤ x - F.neg.t * y := by
  have xp : 0 ≤ x := by linarith [F.pos.mlarge]
  linarith only [w, hx, xp, mul_le_mul_of_nonneg_left hy F.neg.ht.le,
    mul_le_mul_of_nonneg_right F.neg.small xp,
    mul_le_mul_of_nonneg_right F.neg.small (Nat.cast_nonneg (α := ℝ) F.pos.m)]

/-- Translate the next cut by (1,M+σ') and fill the single upright strip. -/
theorem advance {W σ' M H q : ℝ} (h : l.Bounds W σ' M) (w : W ∈ Icc 1 (3 / 2 * (F.pos.m : ℝ)))
    (level : M ∈ Icc ((F.pos.m : ℝ) / 2) (2 * F.pos.m)) (height : 3 * F.pos.m ≤ H)
    (tail : Fits (angles F : Set ℝ)
      (remaining F.neg.t (W - 1 + F.neg.t * (M + σ')) (H - (M + σ')) (σ' * ·)) q) :
    Fits (angles F : Set ℝ) (remaining F.neg.t W H (l.σ * ·))
      (F.pos.m * (l.b : ℝ) + (H - (M + σ') - 1) + q) := by
  have small : F.pos.s ≤ 1 / 8 := by linarith [F.pos.shi, F.pos.psmall]
  have level_lo := level.1
  have level_hi := level.2
  have s := h.slope
  refine FourAngles.advance (G := fun x => M + σ' * x) (by simp [angles]) F.neg.ht w.1
    (by linarith [s.1, F.pos.mlarge]) (by linarith [s.2, F.pos.mlarge]) ?_ ?_ ?_ ?_ tail
  · intro x xp
    have bot := mul_le_mul_of_nonneg_right (l.σle.trans small) xp.le
    rcases le_total x (2 * F.pos.m : ℝ) with near | far
    · left
      linarith only [bot, near, level_lo, F.pos.mlarge, mul_nonneg s.1 xp.le]
    · exact Or.inr (Layer.far w.2 far (by linarith [F.pos.mlarge]))
  · intro x hx
    exact add_le_add_right (mul_le_of_le_one_right s.1 hx.2.le) _
  · intro x _
    exact le_of_eq (by ring)
  · apply (l.fits h).mono _ le_rfl
    rintro z ⟨xp,edge,bot,top⟩
    unfold Y at bot
    unfold Frame.X at edge
    have bound := mul_le_mul_of_nonneg_right (s.2.trans small) xp.le
    have near : z.1 < 2 * F.pos.m := by
      by_contra! far
      exact edge.not_ge (Layer.far w.2 far (by linarith))
    exact ⟨⟨xp, edge, by linarith, by linarith [F.pos.mlarge]⟩, by linarith⟩

end Layer

end SquarePacking.WastedSpace.ThreeAngles
