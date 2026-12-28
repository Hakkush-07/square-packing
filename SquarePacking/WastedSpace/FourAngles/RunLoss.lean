module

public import SquarePacking.WastedSpace.FourAngles.RunHeight
public import SquarePacking.WastedSpace.FourAngles.RunScales
import Mathlib.Tactic.Linarith

/-! # Loss per unit of height up to the first reset -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame} {n : ℕ}

theorem sum_charge_bound {δ C : ℝ} (bounds : ∀ i < n,
    charge f δ (drift f i) + charge f δ (middle (drift f i) f.p) ≤ C) :
    runCharge f δ n ≤ n * C := by
  unfold runCharge
  calc
    _ ≤ ∑ _i ∈ Finset.range n, C :=
      Finset.sum_le_sum fun i hi => bounds i (Finset.mem_range.mp hi)
    _ = _ := by simp

theorem layer_charge_bound (small : f.t ≤ 1 / 100000000) {u : ℝ} (hu : u ≤ 2 * eta f) :
    charge f (slack f.t) u ≤ (2 + 5 * eta f) * f.p * f.m := by
  have m := Nat.cast_nonneg (α := ℝ) f.m
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left (slack_charge small) m,
    mul_le_mul_of_nonneg_left hu (mul_nonneg m f.pnn)]

theorem run_charge_bound (small : f.t ≤ 1 / 100000000) (hn : n ≤ firstReset f) :
    runCharge f (slack f.t) n ≤ n * (2 * (2 + 5 * eta f) * f.p * f.m) := by
  apply sum_charge_bound
  intro i hi
  have pre := hi.trans_le hn
  have h : drift f i ≤ 2 * eta f := by linarith [before_reset f pre,eta_pos f]
  linarith only [layer_charge_bound small h, layer_charge_bound small (before_bounds small pre).2]

namespace Run

variable {W H d : ℝ} (r : Run f W H (slack f.t) n d)
include r

/-- The endpoint error in the height costs at most one extra η in the
coefficient. This holds for every prefix, even one consisting of a single pair. -/
theorem loss_rate (tm : f.t * f.m = 1) (small : f.t ≤ 1 / 100000000)
    (w : W ∈ window f (slack f.t) 0) (hn : n ≤ firstReset f) :
    runCharge f (slack f.t) n ≤ (2 + 6 * eta f) * f.p * d := by
  have c : 0 ≤ 2 + 6 * eta f := by linarith [eta_pos f]
  have rate := mul_nonneg c f.pnn
  rcases Nat.eq_zero_or_pos n with eq | pos
  · subst n
    simpa [runCharge] using mul_nonneg rate (le_trans (by positivity) r.rise.1)
  have a : 1 ≤ (n : ℝ) := by exact_mod_cast pos
  have b := mul_le_mul_of_nonneg_right a (show 0 ≤ (f.m : ℝ) * eta f by linarith [eta_mass f])
  have e : 4 * (2 + 6 * eta f) ≤ 2 * n * f.m * eta f := by
    linarith only [b,eta_mass f,eta_le f]
  linarith only [run_charge_bound small hn,
    mul_le_mul_of_nonneg_left (r.height_bounds tm w).1 rate, mul_le_mul_of_nonneg_right e f.pnn]

end Run

end SquarePacking.WastedSpace.FourAngles
