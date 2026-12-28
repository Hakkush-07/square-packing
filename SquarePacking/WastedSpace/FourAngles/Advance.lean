module

public import SquarePacking.WastedSpace.FourAngles.Packing
public import SquarePacking.WastedSpace.FourAngles.Cuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Advancing an ordinary layer in a tall wall -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Layer

variable {f : Frame} (l : Layer f)

/-- Beyond twice the nominal width the side wall already lies above
both affine cuts. This avoids imposing any upper bound on the wall height. -/
theorem far {W x y : ℝ} (w : W ≤ 3 / 2 * f.m) (hx : 2 * f.m ≤ x)
    (hy : y ≤ 2 * f.m + x / 8) : W ≤ x - f.t * y := by
  have xp : 0 ≤ x := by linarith [f.mlarge]
  linarith only [w, hx, xp, mul_le_mul_of_nonneg_left hy f.ht.le,
    mul_le_mul_of_nonneg_right f.small xp,
    mul_le_mul_of_nonneg_right f.small (Nat.cast_nonneg (α := ℝ) f.m)]

/-- Translate the next cut by (1,M+σ') and fill the single upright strip. -/
theorem advance {W σ' M H q : ℝ} (h : l.Bounds W σ' M) (w : W ∈ Icc 1 (3 / 2 * (f.m : ℝ)))
    (level : M ∈ Icc ((f.m : ℝ) / 2) (2 * f.m)) (height : 3 * f.m ≤ H)
    (tail : Fits (angles f : Set ℝ)
      (remaining f.t (W - 1 + f.t * (M + σ')) (H - (M + σ')) (σ' * ·)) q) :
    Fits (angles f : Set ℝ) (remaining f.t W H (l.σ * ·))
      (f.m * (l.b : ℝ) + (H - (M + σ') - 1) + q) := by
  have small : f.s ≤ 1 / 8 := by linarith [f.shi, f.psmall]
  have level_lo := level.1
  have level_hi := level.2
  have s := h.slope
  refine FourAngles.advance (G := fun x => M + σ' * x) (by simp [angles]) f.ht w.1
    (by linarith [s.1, f.mlarge]) (by linarith [s.2, f.mlarge]) ?_ ?_ ?_ ?_ tail
  · intro x xp
    have bot := mul_le_mul_of_nonneg_right (l.σle.trans small) xp.le
    rcases le_total x (2 * f.m : ℝ) with near | far
    · left
      linarith only [bot, near, level_lo, f.mlarge, mul_nonneg s.1 xp.le]
    · exact Or.inr (Layer.far w.2 far (by linarith [f.mlarge]))
  · intro x hx
    exact add_le_add_right (mul_le_of_le_one_right s.1 hx.2.le) _
  · intro x _
    exact le_of_eq (by ring)
  · apply (l.fits h).mono _ le_rfl
    rintro z ⟨xp,edge,bot,top⟩
    unfold Y at bot
    unfold Frame.X at edge
    have bound := mul_le_mul_of_nonneg_right (s.2.trans small) xp.le
    have near : z.1 < 2 * f.m := by
      by_contra! far
      exact edge.not_ge (Layer.far w.2 far (by linarith))
    exact ⟨⟨xp, edge, by linarith, by linarith [f.mlarge]⟩, by linarith⟩

end Layer

end SquarePacking.WastedSpace.FourAngles
