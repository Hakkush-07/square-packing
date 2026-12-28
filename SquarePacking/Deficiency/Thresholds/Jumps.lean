module

public import SquarePacking.Deficiency.Thresholds.Excursions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # Sparse multiplicative jumps of K

The sum of the logarithms of the ratios telescopes. The order bounds
therefore control the number of large ratios on every dyadic interval.
-/

@[expose] public section
noncomputable section

open Filter Asymptotics

namespace SquarePacking.Deficiency.Thresholds

/-- Count jumps by a factor of at least 1 + ε in [m,n). -/
def jumps (ε : ℝ) (m n : ℕ) : ℕ :=
  ((Finset.Ico m n).filter fun d => 1 + ε ≤ stepRatio d).card

private theorem pos (d : ℕ) : (0 : ℝ) < deletionThreshold d := by
  exact_mod_cast (spec d).1

private theorem log_step (d : ℕ) : Real.log (stepRatio d) =
    Real.log (deletionThreshold (d + 1)) - Real.log (deletionThreshold d) :=
  Real.log_div (pos _).ne' (pos _).ne'

theorem jump_bound {ε : ℝ} (hε : 0 < ε) {m n : ℕ} (h : m ≤ n) :
    (jumps ε m n : ℝ) * Real.log (1 + ε) ≤
      Real.log ((deletionThreshold n : ℝ) / deletionThreshold m) := by
  let s := (Finset.Ico m n).filter fun d => 1 + ε ≤ stepRatio d
  calc
    _ = ∑ _ ∈ s, Real.log (1 + ε) := by simp [jumps, s]
    _ ≤ ∑ d ∈ s, Real.log (stepRatio d) := Finset.sum_le_sum fun _ hd =>
      Real.log_le_log (by positivity) (Finset.mem_filter.mp hd).2
    _ ≤ ∑ d ∈ Finset.Ico m n, Real.log (stepRatio d) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      intro d _ _
      apply Real.log_nonneg
      rw [← sub_nonneg, stepRatio_sub_one]
      positivity
    _ = _ := by
      rw [Real.log_div (pos _).ne' (pos _).ne']
      simp only [log_step]
      exact Finset.sum_Ico_sub (fun d => Real.log (deletionThreshold d)) h

/-- For each fixed relative size there is a uniform bound per doubling,
including the finite initial range. -/
theorem dyadic_jumps {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ n : ℕ, jumps ε n (2 * n) ≤ C := by
  obtain ⟨a, b, ha, hb, h⟩ := normalized_bounds
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  let B := b * (2 : ℝ) ^ (8 / 3 : ℝ) / a
  obtain ⟨C, hC⟩ := exists_nat_ge (Real.log B / Real.log (1 + ε))
  refine ⟨max N C, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast (hN n hn).2
    have lo := (hN n hn).1.1
    have hi := (hN (2 * n) (by omega)).1.2
    unfold normalized at lo hi
    rw [le_div_iff₀ (by positivity)] at lo
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
      Real.mul_rpow (by positivity) (by positivity)] at hi
    have ratio : (deletionThreshold (2 * n) : ℝ) / deletionThreshold n ≤ B := by
      apply (div_le_div₀ (by positivity) hi (by positivity) lo).trans
      rw [← mul_assoc, mul_div_mul_right _ _ (by positivity)]
    apply le_trans _ (le_max_right N C)
    apply (Nat.cast_le (α := ℝ)).mp
    apply le_trans _ hC
    apply (le_div_iff₀ (Real.log_pos (by linarith : 1 < 1 + ε))).mpr
    exact (jump_bound hε (by omega : n ≤ 2 * n)).trans
      (Real.log_le_log (div_pos (pos _) (pos _)) ratio)
  · apply le_trans _ (le_max_left N C)
    apply le_trans (Finset.card_filter_le ..)
    rw [Nat.card_Ico]
    omega

/-- Up to N, there are at most logarithmically many jumps of fixed relative size. -/
theorem logarithmic_jumps {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => (jumps ε 1 n : ℝ)) =O[atTop] (fun n => Real.log (n : ℝ)) := by
  obtain ⟨_, b, _, hb, h⟩ := normalized_bounds
  have growth : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply IsBigO.of_bound ((|Real.log b| + 8 / 3) / Real.log (1 + ε))
  filter_upwards [h, eventually_ge_atTop 1, growth.eventually (eventually_ge_atTop 1)]
    with n hn hn' logn
  have pn : (0 : ℝ) < n := by exact_mod_cast hn'
  have up := hn.2
  unfold normalized at up
  rw [div_le_iff₀ (by positivity)] at up
  have bound := (jump_bound hε hn').trans
    (Real.log_le_log (div_pos (pos _) (pos _))
      ((div_le_self (pos _).le (by exact_mod_cast (spec 1).1)).trans up))
  rw [Real.log_mul hb.ne' (by positivity), Real.log_rpow pn] at bound
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.log_natCast_nonneg _),
    div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by linarith : 1 < 1 + ε))]
  have le := (le_abs_self (Real.log b)).trans (le_mul_of_one_le_right (abs_nonneg _) logn)
  linarith

end SquarePacking.Deficiency.Thresholds
