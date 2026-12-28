module

public import SquarePacking.WastedSpace.FourAngles.OrdinaryRun
import Mathlib.Tactic.Linarith

/-! # The last incomplete run beyond the usual switch -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame} {W H : ℝ} {n : ℕ}

theorem extended_scale (hn : n ≤ 10 * firstReset f) :
    (n : ℝ) * f.p ≤ 8 / 3 * eta f := by
  have a : (n : ℝ) ≤ 10 * (firstReset f : ℝ) := by exact_mod_cast hn
  linarith only [before_last f, p_le_eta f, f.pp, mul_le_mul_of_nonneg_right a f.pnn]

theorem extended_drift (hn : n ≤ 10 * firstReset f) : drift f n ≤ 12 * eta f := by
  have a : 4 * f.p + 2 * f.p ^ 2 ≤ 9 / 2 * f.p := by
    linarith only [Layer.p_sq f, f.t_le, f.ht]
  linarith only [drift_upper f n, extended_scale (f := f) hn,
    mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) n)]

theorem eta_of_large_size (tm : f.t * f.m = 1) (large : 2 ^ 49 ≤ f.m) :
    eta f ≤ 1 / 64 := by
  apply eta_of_slope (by norm_num)
  have a : (2 : ℝ) ^ 49 ≤ f.m := by exact_mod_cast large
  linarith only [tm, mul_le_mul_of_nonneg_left a f.ht.le]

theorem short_slope (tiny : eta f ≤ 1 / 64) : f.t ≤ 1 / 100000000 := by
  have a := pow_le_pow_left₀ (eta_pos f).le tiny 8
  rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, eta_fourth] at a
  linarith only [a, f.psq, Layer.t_sq f, f.ht]

theorem extended_charge (tiny : eta f ≤ 1 / 64) (hn : n ≤ 10 * firstReset f) :
    runCharge f (slack f.t) n ≤ 16 * eta f * f.m := by
  have mp := mul_nonneg (Nat.cast_nonneg (α := ℝ) f.m) f.pnn
  have bound (u : ℝ) (hu : u ≤ 1 / 4) :
      charge f (slack f.t) u ≤ 3 * f.p * f.m := by
    unfold charge
    linarith only [mp,mul_le_mul_of_nonneg_left hu mp, mul_le_mul_of_nonneg_left tiny mp,
      mul_le_mul_of_nonneg_left (slack_charge (short_slope tiny)) (Nat.cast_nonneg (α := ℝ) f.m)]
  have cost : runCharge f (slack f.t) n ≤ n * (6 * f.p * f.m) := by
    apply sum_charge_bound
    intro i hi
    have d : drift f i ≤ 1 / 5 := by
      linarith only [tiny, extended_drift (f := f) (hi.le.trans hn)]
    linarith only [bound _ (by linarith only [d] : drift f i ≤ 1 / 4),
      bound _ (middle_bounds (f := f) (drift_nonneg f i) d).2]
  linarith only [cost, mul_le_mul_of_nonneg_right (extended_scale (f := f) hn)
    (Nat.cast_nonneg (α := ℝ) f.m)]

/-- There is no need to start another reset in the last 20Jm of height.
After 10J pairs the exact height correction would leave at most four units,
so the headroom test must have stopped the run by then. -/
theorem last_run (tm : f.t * f.m = 1) (tiny : eta f ≤ 1 / 64)
    (w : W ∈ window f (slack f.t) 0) (hp : 0 ≤ H)
    (short : H ≤ 20 * (firstReset f : ℝ) * f.m) :
    ∃ n ≤ 10 * firstReset f, ∃ d, Run f W H (slack f.t) n d ∧
      H - d ∈ Ico 0 (5 * (f.m : ℝ)) ∧ drift f n ≤ 12 * eta f ∧
      runCharge f (slack f.t) n ≤ 16 * eta f * f.m := by
  have h : ∀ i < 10 * firstReset f, drift f i ≤ 1 / 5 := by
    intro i hi
    linarith only [extended_drift (f := f) hi.le, tiny]
  obtain ⟨k,hk,d,r,stop⟩ := Run.greedy tm (slack_bounds f.ht (short_slope tiny))
    w hp _ h
  refine ⟨k,hk,d,r,⟨r.residual.1,?_⟩,extended_drift hk,extended_charge tiny hk⟩
  rcases stop with eq | done
  · subst k
    have lo := (r.height_bounds tm w).1
    push_cast at lo
    linarith only [lo,short,f.mlarge]
  · exact done

end SquarePacking.WastedSpace.FourAngles
