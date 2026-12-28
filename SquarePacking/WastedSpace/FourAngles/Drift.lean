module

public import SquarePacking.WastedSpace.FourAngles.Pair
import Mathlib.Tactic.Linarith

/-! # Drift of the lower cut under consecutive ordinary pairs -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

/-- The switch to the reset construction is made at the first crossing of η. -/
def eta (f : Frame) := f.p ^ (1 / 4 : ℝ)

def drift (f : Frame) : ℕ → ℝ
  | 0 => 0
  | i + 1 => afterPair (drift f i) f.p

variable (f : Frame)

theorem eta_pos : 0 < eta f := Real.rpow_pos_of_pos f.pp _

theorem eta_fourth : eta f ^ 4 = f.p := by
  unfold eta
  rw [← Real.rpow_mul_natCast f.pnn, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num,
    Real.rpow_one]

theorem eta_le : eta f ≤ 1 / 4 := by
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by norm_num)
  rw [eta_fourth]
  linarith [f.psmall]

theorem p_le_eta : 64 * f.p ≤ eta f := by
  have a := pow_le_pow_left₀ (eta_pos f).le (eta_le f) 3
  have b := mul_le_mul_of_nonneg_left a (eta_pos f).le
  linarith only [b, eta_fourth f]

@[simp] theorem drift_zero : drift f 0 = 0 := rfl

theorem drift_succ (i : ℕ) : drift f (i+1) = afterPair (drift f i) f.p := rfl

theorem drift_nonneg (i : ℕ) : 0 ≤ drift f i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have a : 0 ≤ 1 - f.p ^ 2 := by linarith [Layer.p_sq f, f.small]
    rw [drift_succ, afterPair]
    linarith only [mul_nonneg a ih, f.pp, sq_nonneg f.p]

theorem drift_step (i : ℕ) :
    drift f (i+1) ≤ drift f i + (4 * f.p + 2 * f.p ^ 2) := by
  rw [drift_succ, afterPair]
  linarith only [mul_nonneg (sq_nonneg f.p) (drift_nonneg f i)]

theorem drift_upper (i : ℕ) : drift f i ≤ i * (4 * f.p + 2 * f.p ^ 2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ]
    linarith only [ih, drift_step f i]

theorem drift_le (i : ℕ) : drift f i ≤ 5 * i * f.p := by
  have a : 4 * f.p + 2 * f.p ^ 2 ≤ 5 * f.p := by linarith [Layer.p_sq f, f.t_le, f.ht]
  linarith only [drift_upper f i, mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) i)]

/-- Every step that starts below the threshold advances by at least 4p. -/
theorem drift_lower (n : ℕ) (before : ∀ i < n, drift f i < eta f) :
    4 * n * f.p ≤ drift f n := by
  induction n with
  | zero => simp
  | succ i ih =>
    have a := ih fun j hj => before j (Nat.lt_succ_of_lt hj)
    have b : 0 ≤ 2 - drift f i := by linarith [before i (Nat.lt_succ_self _), eta_le f]
    rw [drift_succ, afterPair, Nat.cast_succ]
    linarith only [a, mul_nonneg (sq_nonneg f.p) b]

theorem crosses : ∃ n, eta f ≤ drift f n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (eta f / (4 * f.p))
  have a := (div_lt_iff₀ (show 0 < 4 * f.p by linarith [f.pp])).mp hn
  by_contra! h
  linarith only [a, h n, drift_lower f n (fun i _ => h i)]

/-- Number of ordinary pairs in a run before the switch. -/
def firstReset := Nat.find (crosses f)

theorem firstReset_hit : eta f ≤ drift f (firstReset f) := Nat.find_spec (crosses f)

theorem before_reset {i : ℕ} (hi : i < firstReset f) : drift f i < eta f :=
  lt_of_not_ge (Nat.find_min (crosses f) hi)

theorem firstReset_pos : 0 < firstReset f := by
  by_contra! h
  have a := firstReset_hit f
  rw [Nat.eq_zero_of_le_zero h, drift_zero] at a
  exact (eta_pos f).not_ge a

end SquarePacking.WastedSpace.FourAngles
