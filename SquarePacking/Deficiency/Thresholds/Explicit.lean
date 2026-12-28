module

public import SquarePacking.Deficiency.Thresholds.Basic
public import SquarePacking.Deficiency.Effective.Bound
public import SquarePacking.Finite.Goebel.Compression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Explicit bounds for the first grid side

The square-root construction gives a quadratic lower bound in Lean.
The sharper exponent uses Hosono's uniform estimate as a hypothesis.
The upper bounds preserve the inputs of the two-angle argument.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Thresholds

private theorem at_start (d : ℕ) :
    d + 1 ≤ packingDeficiency (deletionThreshold d) := by
  rw [packingDeficiency_eq_cStar_add_one (spec d).1]
  exact Nat.succ_le_succ ((spec d).2 _ le_rfl)

/-- Invert the upright and single-tilt construction, with no external input. -/
theorem quadratic_lower {d : ℕ} (hd : 1 ≤ d) :
    (d - 1) ^ 2 ≤ 32 * deletionThreshold d := by
  have le := (Nat.cast_le (α := ℝ)).mpr (at_start d)
  have up := le.trans (packingDeficiency_sqrt_upper (spec d).1)
  rw [Nat.cast_add_one] at up
  have bound : ((d - 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (2 * deletionThreshold d) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    linarith
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) bound 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at sq
  exact_mod_cast (show ((d - 1 : ℕ) : ℝ) ^ 2 ≤ 32 * (deletionThreshold d : ℝ) by linarith)

/-- The strict lower endpoint must be rounded up even at an integer. -/
theorem lower_test (d k : ℕ) :
    ⌊(((d : ℝ) + 1) / 25) ^ (8 / 3 : ℝ)⌋₊ + 1 ≤ k ↔
      (d + 1) ^ 8 < 25 ^ 8 * k ^ 3 := by
  rw [← Nat.lt_iff_add_one_le, Nat.floor_lt (by positivity),
    ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0),
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  rw [div_pow, div_lt_iff₀ (by norm_num), mul_comm]
  norm_cast

/-- Hosono, Theorem 1, supplies the strict inequality on D for k ≥ 2. -/
theorem hosono_lower
    (uniform : ∀ k : ℕ, 2 ≤ k → (packingDeficiency k : ℝ) < 25 * (k : ℝ) ^ (3 / 8 : ℝ))
    {d : ℕ} (hd : 1 ≤ d) :
    ⌊(((d : ℝ) + 1) / 25) ^ (8 / 3 : ℝ)⌋₊ + 1 ≤ deletionThreshold d := by
  have lt := ((Nat.cast_le (α := ℝ)).mpr (at_start d)).trans_lt (uniform _ (two_le hd))
  rw [Nat.cast_add_one, mul_comm, ← div_lt_iff₀ (by norm_num : (0 : ℝ) < 25)] at lt
  have bound := Real.rpow_lt_rpow (by positivity) lt (by norm_num : (0 : ℝ) < 8 / 3)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show (3 / 8 : ℝ) * (8 / 3) = 1 by norm_num,
    Real.rpow_one] at bound
  exact (Nat.floor_lt (by positivity)).mpr bound

/-- Exact integer test for both upper endpoints, including equality. -/
theorem upper_test (a d k : ℕ) :
    ⌈(a : ℝ) / 2 * (d : ℝ) ^ (8 / 3 : ℝ)⌉₊ ≤ k ↔ a ^ 3 * d ^ 8 ≤ (2 * k) ^ 3 := by
  rw [Nat.ceil_le, div_mul_eq_mul_div, div_le_iff₀ (by norm_num), mul_comm (k : ℝ),
    ← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0),
    mul_pow (a : ℝ), ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  norm_cast

private theorem of_integer_test {a d : ℕ} (ha : 3 ≤ a) (hd : 1 ≤ d)
    (test : ∀ k : ℕ, 2 ≤ k → a ^ 3 * d ^ 8 ≤ (2 * k) ^ 3 → minimumSide (k ^ 2 - d) = k) :
    deletionThreshold d ≤ ⌈(a : ℝ) / 2 * (d : ℝ) ^ (8 / 3 : ℝ)⌉₊ := by
  have start : 2 ≤ ⌈(a : ℝ) / 2 * (d : ℝ) ^ (8 / 3 : ℝ)⌉₊ := by
    by_contra! h
    have le := (upper_test a d 1).mp (by omega)
    have ge := Nat.mul_le_mul (Nat.pow_le_pow_left ha 3) (Nat.pow_le_pow_left hd 8)
    omega
  apply (le_iff (by omega)).mpr
  intro k hk
  exact (minimumSide_iff (by omega)).mp (test k (start.trans hk) ((upper_test a d k).mp hk))

theorem effective_upper (eight : Effective.Eight) (red : Effective.Reduction)
    (checks : Effective.Checks) {d : ℕ} (hd : 1 ≤ d) :
    deletionThreshold d ≤ ⌈23 / 2 * (d : ℝ) ^ (8 / 3 : ℝ)⌉₊ := by
  simpa using of_integer_test (a := 23) (by decide) hd
    (fun _ hk h => Effective.integer eight red checks hk h)

/-- The Fourier tail has a better constant and avoids the small-grid inputs. -/
theorem large_upper (red : Effective.Reduction) (test : Effective.Tail.Triangle)
    {d : ℕ} (hd : 101 ≤ d) :
    deletionThreshold d ≤ ⌈19 / 2 * (d : ℝ) ^ (8 / 3 : ℝ)⌉₊ := by
  simpa using of_integer_test (a := 19) (d := d) (by decide) (by omega)
    (fun _ _ h => Effective.large red test hd h)

/-- A single checked row can start earlier than the uniform formula. -/
theorem upper_of_rates (red : Effective.Reduction) {d m : ℕ}
    (lo : 9 ≤ d) (hi : d ≤ 100) (hm : d < m ^ 2) (test : Effective.Rates d m) :
    deletionThreshold d ≤ m := by
  have pos : 1 ≤ m := Nat.pos_of_ne_zero fun eq => by simp [eq] at hm
  refine (le_iff_minimumSide pos).mpr ⟨hm, fun k hk => ?_⟩
  apply le_antisymm ((minimumSide_mono (Nat.sub_le ..)).trans_eq (minimumSide_sq k))
  by_contra! lt
  obtain ⟨z, ⟨p⟩⟩ := red.levels d k lo hi (hm.trans_le (Nat.pow_le_pow_left hk _)) lt
  exact Effective.no_path test (by exact_mod_cast hk) p

end SquarePacking.Deficiency.Thresholds
