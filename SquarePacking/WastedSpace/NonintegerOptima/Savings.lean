module

public import SquarePacking.WastedSpace.NonintegerOptima.Optimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # How much side length the third orientation saves -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.NonintegerOptima

open CompressionAngles

private theorem upper_two :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → r < 1 →
      orientationWaste 2 (k - r) ≤ 144 * U k r := by
  obtain ⟨_, _, low⟩ := two_orientation_below_bounds
  obtain ⟨_, _, high⟩ := two_orientation_above_bounds
  filter_upwards [low, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((4000000 : ℝ) ^ 3 + 1)] with k below size
  intro r hr lt
  have hk : 2 ≤ (k : ℝ) := by linarith
  have up := U_pos (by linarith : 0 < (k : ℝ)) r
  rcases le_total r (1 / 2) with half | half
  · exact (below hr half).2.trans (mul_le_mul_of_nonneg_right (by norm_num) up.le)
  let m := k - 1
  have mm : (m : ℝ) = k - (1 : ℝ) := prev hk
  have z := (high (k := m) (r := 1 - r) (by linarith) (by linarith) (by linarith)).2
  rw [show (m : ℝ) + (1 - r) = k - r by linarith] at z
  have step : (m : ℝ) ^ (2 / 3 : ℝ) ≤ 2 * U k r := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
    rw [power (Nat.cast_nonneg m), mm]
    linarith [U_cube (k := k) hr.le, mul_le_mul_of_nonneg_left half (sq_nonneg (k : ℝ)),
      sq_nonneg (k : ℝ)]
  exact z.trans ((mul_le_mul_of_nonneg_left ((min_le_right ..).trans step)
    (by norm_num : (0 : ℝ) ≤ 72)).trans_eq (by ring))

/-- Approach a restricted optimum from the left while keeping the
same upper integer. A short positive displacement suffices. -/
private theorem left_waste :
    ∀ᶠ k : ℕ in atTop, ∀ {r : ℝ} {n : ℕ},
      side 2 n = k - r → 0 < r → r < 1 → side 2 n ^ 2 - n ≤ 290 * U k r := by
  filter_upwards [upper_two, tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 : ℝ)]
    with k upper hk
  intro r n eq hr lt
  have kp : 0 < (k : ℝ) := by linarith
  have up := U_pos kp r
  let t := min ((1 - r) / 2) (U k r / k)
  have tp : 0 < t := lt_min (by linarith) (by positivity)
  have tk : t * k ≤ U k r := (le_div_iff₀ kp).mp (min_le_right ..)
  have t1 : r + t < 1 := by linarith [show t ≤ (1 - r) / 2 from min_le_left ..]
  have z := (before (n := n) (b := 2) (x := k - (r + t)) (by linarith) (by linarith)).le.trans
    (upper _ (by positivity) t1)
  rw [eq]
  linarith only [z, shifted kp hr tp tk, tk, mul_pos hr tp, sq_nonneg t]

/-- This comparison uses a nonintegral *restricted* optimum. -/
theorem savings :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (¬∃ m : ℕ, side 2 n = m) →
      let k := ⌈side 2 n⌉₊
      let r := (k : ℝ) - side 2 n
      c * U k r / k ≤ side 2 n - side 3 n ∧
      side 2 n - side 3 n ≤ side 2 n - minimumSide n ∧
      side 2 n - minimumSide n ≤ 580 * U k r / k := by
  obtain ⟨c, hc, improve⟩ := improvement
  have tend := large_ceiling (minimum_le (b := 2) (by decide))
  refine ⟨c, hc, ?_⟩
  filter_upwards [tend.eventually improve, tend.eventually left_waste,
    tend.eventually (eventually_ge_atTop 2)] with n better upper hk
  intro ni k r
  obtain ⟨hl, P, ang⟩ := side_attained (b := 2) (by decide) n
  have big : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hr, lt, many⟩ := gap_data big rfl hl ni
    (fun m h => side_le (grid (by decide) h))
  have eq : side 2 n = k - r := by unfold r; ring
  have kp : 0 < (k : ℝ) := by linarith
  have up := U_pos kp r
  obtain ⟨pos, count⟩ := better P eq hr lt many ang
  have sub : n ≤ orientationPackingNumber 3 (side 2 n - c * U k r / k) :=
    (Nat.cast_le (α := ℝ)).mp ((le_add_of_nonneg_right (mul_pos hc up).le).trans count)
  have fit := side_le (n := n) (b := 3) ⟨pos, packing_of_le_orientationPackingNumber sub⟩
  refine ⟨le_sub_comm.mpr fit, sub_le_sub_left (minimum_le (by decide) _) _, ?_⟩
  apply (le_div_iff₀ kp).mpr
  change r < 1 at lt
  have base := (minimumSide_attained n).1
  have bound : (k : ℝ) ≤ 2 * (side 2 n + minimumSide n) := by linarith
  linarith only [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr (minimum_le (b := 2)
    (by decide) n)), upper eq hr lt, minimum_area n]

end SquarePacking.WastedSpace.NonintegerOptima
