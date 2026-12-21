module

public import SquarePacking.WastedSpace.HalfInteger
public import SquarePacking.WastedSpace.RealSides
public import SquarePacking.WastedSpace.Slicing
public import SquarePacking.Transport.PhaseEdgeFlux

/-! # Minimum wasted area in square packings

`minimumWaste x` is the minimum area left uncovered by unit squares of arbitrary
orientations inside a square of side `x`. In the paper, `integerDistance x` is written `‖x‖`.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace

/-- One absolute constant gives the lower bound for every positive real rectangle and square. -/
theorem uniformWaste_three_fifths :
    ∃ c > (0 : ℝ),
      (∀ a b : ℝ, 0 < a → 0 < b →
        let p := rectangleBoundaryDefect a b
        c * min p (p ^ (3 / 5 : ℝ)) ≤ minimumRectWaste a b) ∧
      ∀ x : ℝ, 0 < x →
        let p := x * integerDistance x
        c * min p (p ^ (3 / 5 : ℝ)) ≤ minimumWaste x := by
  obtain ⟨B, hB, bound⟩ := rectangleBoundaryDefect_five_thirds
  simpa only [show (5 / 3 : ℝ)⁻¹ = 3 / 5 by norm_num] using
    uniformWaste_of_defect_bound hB (by norm_num : (1 : ℝ) ≤ 5 / 3) bound

/-- At half-integer sides the distance in the rectangle theorem is exactly one half. -/
theorem halfInteger_three_fifths :
    ∃ c > (0 : ℝ), ∀ k : ℕ,
      c * (k : ℝ) ^ (3 / 5 : ℝ) ≤ minimumWaste ((k : ℝ) + 1 / 2) := by
  obtain ⟨c, hc, _, lower⟩ := uniformWaste_three_fifths
  refine ⟨c / 2, half_pos hc, fun k => ?_⟩
  let x := (k : ℝ) + 1 / 2
  have hx : 0 < x := halfSide_pos k
  have dist : integerDistance x = 1 / 2 := by
    rw [integerDistance, show x = (k : ℝ) + 2⁻¹ by simp [x, one_div], round_natCast_add,
      round_two_inv, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [show (k : ℝ) + 2⁻¹ - (k + 1) = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]
  have hk : (k : ℝ) ^ (3 / 5 : ℝ) ≤ k := by
    cases k with
    | zero => norm_num
    | succ n =>
      apply Real.rpow_le_self_of_one_le
      · exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      · norm_num
  have hpow : (k : ℝ) ^ (3 / 5 : ℝ) / 2 ≤ (x * (1 / 2)) ^ (3 / 5 : ℝ) := by
    rw [Real.mul_rpow hx.le (by norm_num), div_eq_mul_inv]
    apply mul_le_mul
    · exact Real.rpow_le_rpow (Nat.cast_nonneg k) (by dsimp [x]; linarith) (by norm_num)
    · simpa only [one_div] using (Real.self_le_rpow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num) (by norm_num : (3 / 5 : ℝ) ≤ 1))
    · positivity
    · positivity
  have h := lower x hx
  rw [dist] at h
  apply le_trans _ h
  rw [show c / 2 * (k : ℝ) ^ (3 / 5 : ℝ) = c * ((k : ℝ) ^ (3 / 5 : ℝ) / 2) by ring]
  exact mul_le_mul_of_nonneg_left (le_min (by dsimp [x]; linarith) hpow) hc.le

/-- Each fixed fractional part strictly between zero and one gives the same exponent. -/
theorem minimumWaste_fixed_fraction_three_fifths {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in Filter.atTop,
      c * (k : ℝ) ^ (3 / 5 : ℝ) ≤ minimumWaste ((k : ℝ) + r) := by
  obtain ⟨c, hc, lower⟩ := minimumWaste_fixed_fraction_of_one_div_le hr hr'
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (1 / integerDistance r)
  refine ⟨c, hc, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
  exact lower k (hk₀.trans (by exact_mod_cast hk))

end SquarePacking.WastedSpace
