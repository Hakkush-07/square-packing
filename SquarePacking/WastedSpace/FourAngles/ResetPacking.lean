module

public import SquarePacking.WastedSpace.FourAngles.ResetEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Exactly one tile for each of the mb reset slots -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Reset

variable {f : Frame} (l : Reset f)


def tile (i j : ℕ) :=
  if i < l.u.I j then l.row i j else l.col j (i - l.u.I j)

theorem fits : Fits (angles f : Set ℝ) l.region (f.m * (l.b : ℝ)) := by
  apply Fits.of_family (fun a : Fin l.b × Fin f.m => l.tile a.1 a.2)
  · simp [mul_comm]
  · intro a
    unfold tile
    split
    · simp [row,tileAt,angles]
    · unfold col
      split <;> simp [tileAt,angles]
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩ z a
    change z ∈ (l.tile i j).openTile at a
    unfold tile at a
    split at a
    · exact l.inside_row hi hj ‹_› a
    · exact l.inside_col hj (by omega) a
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩ ⟨⟨k,hk⟩,⟨r,hr⟩⟩ z a b
    change z ∈ (l.tile i j).openTile at a
    change z ∈ (l.tile k r).openTile at b
    suffices i = k ∧ j = r from Prod.ext (Fin.ext this.1) (Fin.ext this.2)
    unfold tile at a b
    split at a <;> split at b
    · exact l.row_unique hj hr ‹_› ‹_› a b
    · exact (l.row_col hj hr ‹_› (by omega) a b).elim
    · exact (l.row_col hr hj ‹_› (by omega) b a).elim
    · obtain ⟨e,g⟩ := l.col_unique hj hr (by omega) (by omega) a b
      subst r
      exact ⟨by omega,rfl⟩

theorem low {z : Point} (a : z ∈ l.region) : z.2 < 4*f.m := by
  obtain ⟨xp,edge,_,top⟩ := a
  unfold Profile.Y at top
  unfold Frame.X at edge
  by_contra! hi
  have yp : 0 ≤ z.2 := by linarith [f.mlarge]
  linarith only [xp,hi,top,edge,(l.h.wide l.wide).2,(l.g.F_range xp.le).2,
    (l.u.range z.1).2, l.size.2,f.mlarge,f.psmall,mul_le_mul_of_nonneg_right f.small yp,
    mul_le_mul_of_nonneg_right (show f.s ≤ 1/8 by linarith [f.shi,f.psmall]) xp.le]

end Reset

end SquarePacking.WastedSpace.FourAngles
