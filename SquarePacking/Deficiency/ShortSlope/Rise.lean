module

public import SquarePacking.Deficiency.MovingWindows.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summation by parts along the row

The padding kills the first and last weights. Centering every tile
height at the nominal height therefore leaves the sum unchanged. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows

theorem rise_by_parts {w : ℝ → ℝ} {a D h M L : ℝ} {i j : ℤ}
    (P : Band a D h i j) (W : Padded w D M L) (Y : ℤ → ℝ) (c : ℝ) :
    rise w a h Y i j = ∑ k ∈ Finset.Icc i j,
      (w (h + k - a) - w (h + k - a + 1)) * (Y k - c) := by
  let V := fun k => Y k - c
  have eq : (∑ k ∈ Finset.Icc i j, w (h + k - a) * V (k - 1)) =
      ∑ k ∈ Finset.Icc i j, w (h + k - a + 1) * V k := by
    apply Finset.sum_bij' (fun k _ => Band.shift i j k)
      (fun k _ => (Band.shift i j).symm k) (fun _ => Band.forward) (fun _ => Band.back)
      (fun k _ => (Band.shift i j).symm_apply_apply k)
      (fun k _ => (Band.shift i j).apply_symm_apply k)
    intro k hk
    rw [Band.prev hk]
    split
    · subst k
      rw [P.first_zero W, W.zero (h + j - a + 1) (fun x => by linarith [x.2, P.last.1]),
        zero_mul, zero_mul]
    push_cast
    rw [show h + ((k : ℝ) - 1) - a + 1 = h + k - a by ring]
  have diff (k : ℤ) : Y k - Y (k - 1) = V k - V (k - 1) := by unfold V; ring
  change rise w a h Y i j = ∑ k ∈ Finset.Icc i j,
    (w (h + k - a) - w (h + k - a + 1)) * V k
  unfold rise
  simp_rw [diff, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [eq]

end SquarePacking.Deficiency.ShortSlope
