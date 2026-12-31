module

public import SquarePacking.SquareCovering.Sharp.Board
public import SquarePacking.SquareCovering.Sharp.Minimum
public import SquarePacking.SquareCovering.Profile.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the optimal tilt and normalizing the error -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Sharp

open Construction Profile

variable {L δ u : ℝ}

theorem choose_timing (large : 1000000 ≤ u) : ∃ a, Scale a u := by
  have hu : 0 < u := by linarith only [large]
  let t := 1 / u ^ 4
  have ht : 0 < t := by unfold t; positivity
  have scale : t * u ^ 4 = 1 := div_mul_cancel₀ _ (by positivity)
  have small : t ≤ 1 / 1000000 := by
    have up : 1000000 ≤ u ^ 4 := large.trans (le_self_pow₀ (by linarith) (by decide))
    linarith only [scale,mul_le_mul_of_nonneg_left up ht.le]
  have lower : 4 * t ^ 3 ≤ t ^ 2 / 2 := by
    linarith only [mul_le_mul_of_nonneg_left small (sq_nonneg t),sq_nonneg t]
  exact ⟨⟨t,t ^ 2 / 2,ht,small,lower,by linarith only [sq_nonneg t]⟩,
    large,scale,show 2 * (t ^ 2 / 2) = t ^ 2 by ring⟩

theorem normalized (hl : 0 < L) (hd : 0 < δ) (hu : 0 < u) (eq : L = 96 * δ * u ^ 20) :
    coefficient * (L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)) = 160 * δ * u ^ 12 := by
  have hp := coefficient_pos
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp
  rw [mul_pow,coefficient_pow,outer_pow hl.le hd.le,eq]
  ring

/-- Normalize the two band costs and the four end costs by the same
scale. Here `b` is the normalized wall slope. -/
theorem scaled_cost {z b : ℝ} (hl : 0 < L) (hd : 0 < δ) (hz : 0 < z) (hb : 0 < b)
    (eq : L * z = b * (L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ))) :
    2 * L * z + 16 * √2 * δ / (√z) ^ 3 =
      cost b * (L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)) := by
  let A := L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)
  have ha : 0 < A := by unfold A; positivity
  have p : A ^ 5 = L ^ 3 * δ ^ 2 := outer_pow hl.le hd.le
  change L * z = b * A at eq
  have idn : δ * (√b) ^ 3 = A * (√z) ^ 3 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 3 2, pow_mul, pow_mul,
      Real.sq_sqrt hb.le, Real.sq_sqrt hz.le]
    apply mul_right_cancel₀ (pow_pos ha 3).ne'
    linarith only [congrArg (· * δ ^ 2) (congrArg (· ^ 3) eq),congrArg (· * z ^ 3) p]
  change 2 * L * z + _ = cost b * A
  unfold cost
  rw [add_mul, mul_assoc 2 L, eq, mul_assoc 2 b]
  congr 1
  field_simp
  linarith only [idn]

theorem optimal_slope {a : Timing} (h : Scale a u) (hl : 0 < L) (hd : 0 < δ)
    (eq : L = 96 * δ * u ^ 20) :
    L * a.z = optimizer * (L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)) := by
  have n := normalized hl hd h.up eq
  rw [coefficient_eq] at n
  have stack : L * a.z = 48 * δ * u ^ 12 := by
    rw [eq]
    linarith only [congrArg (· * (δ * u ^ 12)) h.z]
  linarith only [n,stack]

/-- The non-grid case is `δ ≥ L^(-1/2)`. Keeping the two errors
separate is essential when `δ` is small. -/
theorem estimate (hl : 10 ^ 140 ≤ L) (de : δ = ⌈L⌉₊ - L) (hd : 0 < δ)
    (gap : 1 ≤ L * δ ^ 2) :
    ∃ u : ℝ, 1000000 ≤ u ∧ L = 96 * δ * u ^ 20 ∧
      excess ⊤ L ≤ coefficient * (L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ)) +
        10000000000 * (δ * u ^ 11 + u ^ 6) := by
  have hp : 0 < L := by linarith only [hl]
  have lo : 1 ≤ L := by linarith only [hl]
  have d : δ ≤ 1 := by linarith only [de,Nat.ceil_lt_add_one hp.le]
  let u := (L / (96 * δ)) ^ (1 / 20 : ℝ)
  have up : 0 < u := by unfold u; positivity
  have eq : L = 96 * δ * u ^ 20 := by
    unfold u
    rw [← Real.rpow_mul_natCast (by positivity), show (1 / 20 : ℝ) * ↑(20 : ℕ) = 1 by norm_num,
      Real.rpow_one, mul_div_cancel₀ _ (by positivity)]
  have large : 1000000 ≤ u := by
    apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) up.le
    linarith only [hl,eq,mul_le_mul_of_nonneg_right d (pow_nonneg up.le 20)]
  have enough : 100 ≤ δ * u ^ 8 := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
    have idn : L * (L * δ ^ 2) ^ 3 = 96 ^ 4 * (δ * u ^ 8) ^ 10 := by rw [eq]; ring
    linarith only [hl,idn,mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) gap) hp.le]
  obtain ⟨a,h⟩ := choose_timing large
  refine ⟨u,large,eq,?_⟩
  rw [normalized hp hd up eq]
  exact optimized h lo de enough eq

end SquarePacking.SquareCovering.Sharp
