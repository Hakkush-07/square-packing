module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Junction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One step in the two rows

The sign indicates whether the next center lies above or below
the current one. The pitch and vertical errors use only the
current patch and can be charged to its local budget.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y : ι → ℝ} {G : ι → Prop} {h ρ σ : ℝ} {i j : ι}

theorem Patch.signed (P : Patch X Y G h) (sign : |σ| = 1) :
    Patch X (fun i => σ * Y i) G h := by
  rcases eq_or_eq_neg_of_abs_eq sign with rfl | rfl
  · simpa only [one_mul] using P
  simpa only [neg_one_mul] using P.flip

theorem Patch.horizontal (P : Patch X Y G h) (sign : |σ| = 1) :
    Patch (fun i => σ * X i) Y G h :=
  (P.swap.signed sign).swap

def stepError (X Y : ι → ℝ) (σ : ℝ) (i j k : ι) :=
  |X k - X i - 1| + |Y j - Y k - σ|

theorem Patch.advance
    (P : Patch (fun k => X k - X i) (fun k => Y k - Y i) G h)
    (hi : G i) (hj : G j) (pr : 0 < ρ) (sr : ρ ≤ 1 / 10)
    (small : h < ρ ^ 2 / 256) (sign : |σ| = 1)
    (dx : X j - X i ∈ Icc (ρ / 2) (1 - ρ / 2))
    (dy : σ * (Y j - Y i) ∈ Icc (3 / 4) (5 / 4)) :
    ∃ k, stepError X Y σ i j k ≤ 24 * h / ρ := by
  obtain ⟨k, _, _, _, pitch, gap⟩ := (P.signed sign).junction hi hj
    (half_pos pr) (by linarith) (by linarith : 64 * h < (ρ / 2) ^ 2)
    (sub_self _) (by simp) dx dy
  have sq : σ ^ 2 = 1 := by rw [← sq_abs, sign, one_pow]
  have eq : σ * (Y j - Y i) - σ * (Y k - Y i) - 1 = σ * (Y j - Y k - σ) := by
    linarith only [sq]
  rw [eq, abs_mul, sign, one_mul] at gap
  refine ⟨k, (add_le_add pitch gap).trans_eq ?_⟩
  ring

end SquarePacking.WastedSpace.SharpWaste.Charging
