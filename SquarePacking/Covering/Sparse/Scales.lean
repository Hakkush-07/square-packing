module

public import SquarePacking.Covering.Sparse.Discrepancy
public import SquarePacking.Covering.Obstruction

/-! # A nested family of dyadic scales

At level j the reciprocal sine is 2^n, where the next exponent is
floor(17n/16)+1. Its sixteenth power overshoots a prescribed scale
by a controlled amount when this is the first level to reach it.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.Covering.Sparse

def exponent : ℕ → ℕ
  | 0 => 1
  | j + 1 => 17 * exponent j / 16 + 1

def size (j : ℕ) : ℝ := 2 ^ exponent j

theorem index_le (j : ℕ) : j < exponent j := by
  induction j with
  | zero => simp [exponent]
  | succ j ih => rw [exponent]; omega

theorem growth (j : ℕ) : (17 / 16 : ℝ) ^ j ≤ exponent j := by
  induction j with
  | zero => simp [exponent]
  | succ j ih =>
    rw [pow_succ, exponent]
    have h : 17 * exponent j ≤ (17 * exponent j / 16 + 1) * 16 := by omega
    have hr : 17 * (exponent j : ℝ) ≤ (↑(17 * exponent j / 16 + 1 : ℕ) : ℝ) * 16 := by
      exact_mod_cast h
    linarith

theorem size_pos (j : ℕ) : 0 < size j := by unfold size; positivity

theorem exists_radix (j : ℕ) : ∃ D : ℕ, size j ≤ (D : ℝ) ^ 16 := by
  have one : 1 ≤ size j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  exact ⟨⌈size j⌉₊, (Nat.le_ceil _).trans
    (le_self_pow₀ (one.trans (Nat.le_ceil _)) (by decide))⟩

def radix (j : ℕ) := Nat.find (exists_radix j)

theorem fine (j : ℕ) : size j ≤ (radix j : ℝ) ^ 16 := Nat.find_spec (exists_radix j)

theorem radix_pos (j : ℕ) : 1 ≤ (radix j : ℝ) := by
  have pos : 0 < radix j := by
    by_contra! h
    have le := fine j
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_pow (by decide)] at le
    exact (size_pos j).not_ge le
  exact_mod_cast pos

theorem radix_upper {j : ℕ} {x : ℝ} (hx : 1 ≤ x) (le : size j ≤ x ^ 16) :
    (radix j : ℝ) ≤ 2 * x := by
  have n : radix j ≤ ⌈x⌉₊ := Nat.find_min' (exists_radix j)
    (le.trans (pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) 16))
  have h : (radix j : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast n
  linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]

/-- Only levels with 16 ≤ 2^n ≤ N are used. The upper bound ensures
the list can be fixed before a particular board is chosen. -/
def levels (N : ℕ) := (range N).filter fun j => 16 ≤ size j ∧ size j ≤ N

theorem mem_levels {j N : ℕ} : j ∈ levels N ↔ 16 ≤ size j ∧ size j ≤ N := by
  rw [levels, mem_filter, mem_range, and_iff_right_iff_imp]
  intro h
  have le : 2 ^ exponent j ≤ N := by exact_mod_cast (show (2 : ℝ) ^ exponent j ≤ N from h.2)
  exact ((index_le j).trans Nat.lt_two_pow_self).trans_le le

theorem levels_mono : Monotone levels := by
  intro M N h j hj
  obtain ⟨lo, hi⟩ := mem_levels.mp hj
  exact mem_levels.mpr ⟨lo, hi.trans (by exact_mod_cast h)⟩

def logCount (N : ℕ) := Real.log (Real.log N / Real.log 2) / Real.log (17 / 16)

theorem levels_card {N : ℕ} (hN : 2 ≤ N) :
    ((levels N).card : ℝ) ≤ 1 + logCount N := by
  have pos := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have base := Real.log_pos (show (1 : ℝ) < 17 / 16 by norm_num)
  have big : 1 ≤ Real.log N / Real.log 2 := by
    rw [one_le_div pos]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have nonneg : 0 ≤ logCount N := div_nonneg (Real.log_nonneg big) base.le
  have sub : levels N ⊆ range (⌊logCount N⌋₊ + 1) := by
    intro j hj
    have le := Real.log_le_log (size_pos j) (mem_levels.mp hj).2
    rw [size, Real.log_pow] at le
    have bound := (growth j).trans ((le_div_iff₀ pos).mpr le)
    have h := Real.log_le_log (by positivity) bound
    rw [Real.log_pow] at h
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ base).mpr h)))
  have first := card_le_card sub
  rw [card_range] at first
  exact (Nat.cast_le.mpr first).trans (by push_cast; linarith [Nat.floor_le nonneg])

/-- The first exponent reaching p^(16a) has reciprocal sine no larger
than 2 p^(17a). This form avoids all fractional powers. -/
theorem first_level {p : ℝ} (hp : 2 ≤ p) {a : ℕ} (big : 16 ≤ p ^ (16 * a)) :
    ∃ j : ℕ, p ^ (16 * a) ≤ size j ∧ size j ≤ 2 * p ^ (17 * a) := by
  have pp : 0 < p := by linarith
  have hit : ∃ j, p ^ (16 * a) ≤ size j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (p ^ (16 * a)) (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, hj.le.trans (pow_le_pow_right₀ (by norm_num) (index_le j).le)⟩
  let j := Nat.find hit
  have lo : p ^ (16 * a) ≤ size j := Nat.find_spec hit
  have prev (k) (hk : k < j) : size k < p ^ (16 * a) := lt_of_not_ge (Nat.find_min hit hk)
  refine ⟨j, lo, ?_⟩
  clear_value j
  cases j with
  | zero => simp [size, exponent] at lo; linarith
  | succ i =>
    have lower := prev i (by omega)
    rw [size, exponent, pow_succ', mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 16 ≠ 0)).mp
    calc
      _ = (2 : ℝ) ^ (17 * exponent i / 16 * 16) := (pow_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ (exponent i * 17) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = size i ^ 17 := pow_mul _ _ _
      _ ≤ (p ^ (16 * a)) ^ 17 := pow_le_pow_left₀ (size_pos i).le lower.le _
      _ = _ := by rw [← pow_mul, ← pow_mul, show 16 * a * 17 = 17 * a * 16 by omega]

/-- The two applications take (a,b) = (2,3) and (3,4). -/
theorem choose {N a b : ℕ} {p : ℝ} (hp : 2 ≤ p) (fits : p ^ 94 ≤ N)
    (ha : 1 ≤ a) (top : 17 * a < 94) (hb : 17 * a < 16 * b) :
    ∃ j ∈ levels N, p ^ (16 * a) ≤ size j ∧
      (radix j : ℝ) * size j ≤ 4 * p ^ (17 * a + b) := by
  have pone : 1 ≤ p := by linarith
  have pp : 0 < p := by linarith
  have big : 16 ≤ p ^ (16 * a) := by
    exact (show (16 : ℝ) ≤ 2 ^ 4 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) hp 4).trans (pow_le_pow_right₀ pone (by omega)))
  obtain ⟨j, lo, hi⟩ := first_level hp big
  have upper : size j ≤ p ^ (17 * a + 1) := by
    rw [pow_succ']
    exact hi.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  have listed := mem_levels.mpr ⟨big.trans lo,
    upper.trans ((pow_le_pow_right₀ pone top).trans fits)⟩
  have rad : (radix j : ℝ) ≤ 2 * p ^ b := by
    apply radix_upper (one_le_pow₀ pone)
    rw [← pow_mul]
    exact upper.trans (pow_le_pow_right₀ pone (by omega))
  refine ⟨j, listed, lo, ?_⟩
  calc
    _ ≤ 2 * p ^ b * (2 * p ^ (17 * a)) :=
      mul_le_mul rad hi (size_pos j).le (by positivity)
    _ = _ := by rw [pow_add]; ring

end SquarePacking.Covering.Sparse
