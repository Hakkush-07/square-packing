module

public import SquarePacking.WastedSpace.FourAngles.Run
import Mathlib.Tactic.Linarith

/-! # Cancellation of the width errors along an ordinary run -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Run

variable {f : Frame} {W H δ d : ℝ} {n : ℕ} (r : Run f W H δ n d)
include r

/-- Only the two endpoint width errors survive. The error in height
after subtracting the drift correction is at most four for any prefix. -/
theorem height_error (tm : f.t * f.m = 1) (w : W ∈ window f δ 0) :
    |d - 2 * n * f.m - f.m * f.p * drift f n| ≤ 4 := by
  obtain ⟨a,b⟩ := w
  obtain ⟨c,g⟩ := r.width
  unfold endWidth at c g
  unfold target at a b c g
  have h := congrArg (fun z => z * (n : ℝ)) tm
  have e := congrArg (fun z => z * f.p * drift f n) tm
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ f.ht <;> linarith only [a,b,c,g,h,e]

theorem height_bounds (tm : f.t * f.m = 1) (w : W ∈ window f δ 0) :
    d ∈ Icc (2 * (n : ℝ) * f.m - 4) (2 * (n : ℝ) * f.m + 10 * n + 4) := by
  obtain ⟨a,b⟩ := abs_le.mp (r.height_error tm w)
  have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) f.m) f.pnn
  have sq : (f.m : ℝ) * f.p ^ 2 ≤ 2 := by
    linarith only [tm,mul_le_mul_of_nonneg_left (Layer.p_sq f) (Nat.cast_nonneg (α := ℝ) f.m)]
  constructor
  · linarith only [a,mul_nonneg p (drift_nonneg f n)]
  · linarith only [b,mul_le_mul_of_nonneg_left (drift_le f n) p,
      mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α := ℝ) n)]

theorem residual : H - d ∈ Icc 0 H := by
  exact ⟨sub_nonneg.mpr r.fits_height, sub_le_self _ (le_trans (by positivity) r.rise.1)⟩

end Run

end SquarePacking.WastedSpace.FourAngles
