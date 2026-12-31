module

public import SquarePacking.SquareCovering.Enlargement
public import SquarePacking.SquareCovering.Construction.UpperBound
public import SquarePacking.SquareCovering.Lower.PeriodicTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of increasing an integer side by any positive amount -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

open Asymptotics

variable {b : ℕ∞} {k : ℕ}

/-- Extra tiles needed for strict enlargement. At the integer side
itself there is no excess. -/
def extra (b : ℕ∞) (k : ℕ) : ℝ := (enlargement b k : ℝ) - (k : ℝ) ^ 2

theorem one_le_extra (hb : 1 ≤ b) (k : ℕ) : 1 ≤ extra b k := by
  rw [extra, le_sub_iff_add_le, add_comm]
  exact_mod_cast (show k ^ 2 + 1 ≤ enlargement b k from sq_lt_enlargement hb k)

/-- The right-hand limit keeps the constant in the uniform upper bound. -/
theorem extra_upper (hb : 3 ≤ b) (hk : 1 ≤ k) :
    extra b k ≤ 614400 * (k : ℝ) ^ (3 / 5 : ℝ) := by
  have h := number_right (b := b) (le_trans (by norm_num) hb) k
  have lim : Continuous (fun x : ℝ => x ^ 2 + 614400 * x ^ (3 / 5 : ℝ)) :=
    (continuous_id.pow 2).add (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
  rw [extra, sub_le_iff_le_add']
  apply ge_of_tendsto (lim.continuousWithinAt (s := Ioi (k : ℝ)) (x := (k : ℝ)))
  filter_upwards [h, self_mem_nhdsWithin] with x eq gt
  have one : 1 ≤ x := le_trans (by exact_mod_cast hk : (1 : ℝ) ≤ k) (le_of_lt gt)
  have est := excess_three_fifths_upper hb one
  unfold excess at est
  rw [eq] at est
  linarith only [est]

theorem extra_isBigO (hb : 3 ≤ b) :
    extra b =O[atTop] (fun k : ℕ => (k : ℝ) ^ (3 / 5 : ℝ)) := by
  apply IsBigO.of_bound 614400
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_extra (le_trans (by norm_num) hb) k)),
    Real.norm_of_nonneg (by positivity)]
  exact extra_upper hb hk

/-- A right-hand minimizer can always be chosen within a half unit. -/
theorem small_enlargement (hb : 1 ≤ b) (k : ℕ) :
    ∃ L : ℝ, (k : ℝ) < L ∧ 1 / 2 ≤ (⌈L⌉₊ : ℝ) - L ∧ excess b L ≤ extra b k := by
  obtain ⟨d, hd, stable⟩ := enlargement_stable hb k
  let e := min d (1 / 2)
  have he : 0 < e := lt_min hd (by norm_num)
  have gt := lt_add_of_pos_right (k : ℝ) he
  refine ⟨k + e, gt, ?_, ?_⟩
  · have ceil : (k : ℝ) + 1 ≤ ⌈(k : ℝ) + e⌉₊ :=
      by exact_mod_cast (show k + 1 ≤ ⌈(k : ℝ) + e⌉₊ from Nat.lt_ceil.mpr gt)
    linarith only [ceil, show e ≤ 1 / 2 from min_le_right ..]
  · rw [excess, stable e ⟨he, min_le_left ..⟩, extra]
    exact sub_le_sub_left (pow_le_pow_left₀ (Nat.cast_nonneg k) gt.le _) _

/-- The constant stripe alone already forces an unbounded increment. -/
theorem extra_sqrt_lower :
    ∃ c > (0 : ℝ), ∀ {b : ℕ∞} {k : ℕ}, 1 ≤ b → 1 ≤ k → c * √(k : ℝ) ≤ extra b k := by
  obtain ⟨K, hk, bound⟩ := excess_quadratic_lower
  refine ⟨1 / √(4 * K), by positivity, fun {b k} hb hn => ?_⟩
  obtain ⟨L, gt, gap, le⟩ := small_enlargement hb k
  have hl := (show (1 : ℝ) ≤ k by exact_mod_cast hn).trans gt.le
  have pos := zero_le_one.trans hl
  have d := one_le_extra hb k
  have h := bound hb hl
  have first := le_self_pow₀ d (by decide : 2 ≠ 0)
  have sq := pow_le_pow_left₀ (excess_nonneg hb pos) le 2
  have price : (k : ℝ) ≤ 4 * K * extra b k ^ 2 := by
    linarith only [gt, h, mul_le_mul_of_nonneg_left gap pos,
      mul_le_mul_of_nonneg_left (le.trans first) hk.le, mul_le_mul_of_nonneg_left sq hk.le]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by positivity) (zero_le_one.trans d), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact price

/-- An increment smaller than a lower bound for strict enlargement
does not change the largest attainable side. -/
theorem side_eq_of_littleO {p c : ℝ} (hc : 0 < c) {b : ℕ∞} (hb : 1 ≤ b)
    (lower : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ p ≤ extra b k)
    {m : ℕ → ℕ} (hm : (fun k => (m k : ℝ)) =o[atTop] (fun k => (k : ℝ) ^ p)) :
    ∀ᶠ k : ℕ in atTop, side b (k ^ 2 + m k) = k := by
  filter_upwards [lower, hm.def (half_pos hc), eventually_gt_atTop 0] with k lo hi pos
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hi
  refine (side_eq_integer_iff hb).mpr ⟨Nat.le_add_right .., ?_⟩
  have lt : (k : ℝ) ^ 2 + m k < enlargement b k := by
    unfold extra at lo
    linarith only [lo, hi, show 0 < c * (k : ℝ) ^ p by positivity]
  exact_mod_cast lt

theorem side_eq_of_littleO_sqrt (hb : 1 ≤ b) {m : ℕ → ℕ}
    (hm : (fun k => (m k : ℝ)) =o[atTop] (fun k => √(k : ℝ))) :
    ∀ᶠ k : ℕ in atTop, side b (k ^ 2 + m k) = k := by
  obtain ⟨c, hc, lower⟩ := extra_sqrt_lower
  simp_rw [Real.sqrt_eq_rpow] at lower hm
  exact side_eq_of_littleO hc hb ((eventually_ge_atTop 1).mono fun _ hk => lower hb hk) hm

end SquarePacking.SquareCovering
