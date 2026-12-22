module

public import SquarePacking.WastedSpace.NonintegerOptima.Construction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The uniform three-orientation estimate -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.NonintegerOptima

/-- Scale for the obstruction at side k-r. -/
def U (k r : ℝ) := max (Real.sqrt k) ((k ^ 2 * r) ^ (1 / 3 : ℝ))

theorem cube_root {x : ℝ} (h : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  simpa using Real.rpow_inv_natCast_pow h (by decide : (3 : ℕ) ≠ 0)

theorem U_sq {k r : ℝ} (hk : 0 ≤ k) : k ≤ (U k r) ^ 2 :=
  (Real.sq_sqrt hk).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg k) (le_max_left ..) 2)

theorem U_cube {k r : ℝ} (hr : 0 ≤ r) : k ^ 2 * r ≤ (U k r) ^ 3 :=
  (cube_root (by positivity : 0 ≤ k ^ 2 * r)).symm.trans_le
    (pow_le_pow_left₀ (by positivity) (le_max_right ..) 3)

theorem U_pos {k : ℝ} (hk : 0 < k) (r : ℝ) : 0 < U k r :=
  lt_max_of_lt_left (Real.sqrt_pos.mpr hk)

theorem U_le {k r y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (s : k ≤ y ^ 2)
    (t : k ^ 2 * r ≤ y ^ 3) : U k r ≤ y := by
  refine max_le (Real.sqrt_le_iff.mpr ⟨hy, s⟩) ?_
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hy
  rw [cube_root (by positivity)]
  exact t

private def root (k r : ℝ) := min (k ^ (1 / 7 : ℝ)) ((k / r) ^ (1 / 11 : ℝ))

private theorem root_lower {k : ℕ} {r T : ℝ} (hr : 0 < r) (half : r ≤ 2)
    (ht : 1 ≤ T) (big : 2 * T ^ 11 ≤ k) : T ≤ root k r := by
  apply le_min
  · apply le_of_pow_le_pow_left₀ (by decide : (7 : ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
    linarith [pow_le_pow_right₀ ht (show 7 ≤ 11 by decide), one_le_pow₀ ht (n := 7)]
  · apply le_of_pow_le_pow_left₀ (by decide : (11 : ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (show 0 ≤ (k : ℝ) / r by positivity)]
    norm_num
    apply (le_div_iff₀ hr).mpr
    linarith [mul_le_mul_of_nonneg_left half (show 0 ≤ T ^ 11 by positivity)]

private theorem uniform :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ 2 → 4000000 ≤ root k r := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (4000000 : ℝ) ^ 11)]
    with k big
  exact fun _ hr half => root_lower hr half (by norm_num) big

private theorem bound {k : ℕ} {r : ℝ} (hr : 0 < r) (half : r ≤ 2)
    (big : 4000000 ≤ root k r) :
    let x := root k r
    orientationWaste 3 (k - r) ≤ 6752 * ((k : ℝ) / x ^ 4) ∧
      ((k : ℝ) / x ^ 4) ^ 3 * x ≤ (U k r) ^ 3 := by
  intro x
  have xp : 0 < x := by change 4000000 ≤ x at big; linarith
  let q := ⌊x⌋₊
  have l : (q : ℝ) ≤ x := Nat.floor_le xp.le
  have high : x < q + (1 : ℝ) := Nat.lt_floor_add_one x
  change 4000000 ≤ x at big
  have hq : 2000000 ≤ (q : ℝ) := by linarith
  have a : ((k : ℝ) ^ (1 / 7 : ℝ)) ^ 7 = k := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have b : (((k : ℝ) / r) ^ (1 / 11 : ℝ)) ^ 11 = k / r := by
    rw [← Real.rpow_mul_natCast (show 0 ≤ (k : ℝ) / r by positivity)]
    norm_num
  constructor
  · have size := (pow_le_pow_left₀ (Nat.cast_nonneg q) (l.trans (min_le_left ..)) 7).trans_eq a
    have limit := (pow_le_pow_left₀ (Nat.cast_nonneg q) (l.trans (min_le_right ..)) 11).trans_eq b
    apply (at_scale hq hr half size ((le_div_iff₀' hr).mp limit)).trans
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ xp.le (by linarith : x ≤ 2 * q) 4) (Nat.cast_nonneg (α := ℝ) k)]
  · have hx : x ^ 7 = (k : ℝ) ∨ x ^ 11 = (k : ℝ) / r := by
      unfold x root
      rcases le_total ((k : ℝ) ^ (1 / 7 : ℝ)) (((k : ℝ) / r) ^ (1 / 11 : ℝ)) with h | h
      · rw [min_eq_left h]; exact Or.inl a
      · rw [min_eq_right h]; exact Or.inr b
    rcases hx with h | h
    · rw [← h, show x ^ 7 / x ^ 4 = x ^ 3 by field_simp]
      have low := U_sq (r := r) (pow_pos xp 7).le
      have step : x ^ 3 ≤ U (x ^ 7) r := by
        apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (U_pos (pow_pos xp 7) r).le
        linarith [pow_le_pow_right₀ (show 1 ≤ x by linarith) (show 6 ≤ 7 by decide)]
      linarith only [mul_le_mul low step (pow_pos xp 3).le (sq_nonneg _)]
    · apply le_trans _ (U_cube hr.le)
      have eq := (eq_div_iff hr.ne').mp h
      rw [← eq]
      field_simp
      exact le_rfl

/-- Uniform even for arbitrarily small shortfalls and after crossing
one more integer on the way to a shorter side. -/
theorem three_upper :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ 2 →
      orientationWaste 3 (k - r) ≤ 6752 * max ((k : ℝ) ^ (3 / 7 : ℝ))
        ((k : ℝ) ^ (7 / 11 : ℝ) * r ^ (4 / 11 : ℝ)) := by
  filter_upwards [uniform, eventually_ge_atTop 1] with k big hk
  intro r hr half
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  apply (bound hr half (big r hr half)).1.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold root
  rcases le_total ((k : ℝ) ^ (1 / 7 : ℝ)) (((k : ℝ) / r) ^ (1 / 11 : ℝ)) with h | h
  · rw [min_eq_left h, ← Real.rpow_mul_natCast kp.le]
    apply le_max_of_le_left
    rw [div_le_iff₀ (by positivity), ← Real.rpow_add kp]
    norm_num
  · rw [min_eq_right h, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (k : ℝ) / r)]
    apply le_max_of_le_right
    rw [Real.div_rpow kp.le hr.le, div_le_iff₀ (by positivity)]
    norm_num
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity), ← Real.rpow_add kp]
    norm_num

/-- The relative cost decays at least as fast as k^(-1/33), uniformly in r. -/
theorem decay :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ 2 →
      orientationWaste 3 (k - r) * ((k : ℝ) / 2) ^ (1 / 33 : ℝ) ≤ 6752 * U k r := by
  filter_upwards [uniform, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)]
    with k large hk
  intro r hr half
  have nn : 0 ≤ (k : ℝ) / 2 := by positivity
  have le : (((k : ℝ) / 2) ^ (1 / 33 : ℝ)) ^ 3 ≤ root k r := by
    rw [← Real.rpow_mul_natCast nn]
    apply root_lower hr half (Real.one_le_rpow (by linarith) (by positivity))
    rw [← Real.rpow_mul_natCast nn]
    norm_num
    linarith
  obtain ⟨cost, scale⟩ := bound hr half (large r hr half)
  apply (mul_le_mul_of_nonneg_right cost (Real.rpow_nonneg nn _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (U_pos (by linarith) r).le
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left le (by positivity)).trans scale

theorem negligible {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ 2 →
      orientationWaste 3 (k - r) ≤ c * U k r := by
  have grow : Tendsto (fun k : ℕ => ((k : ℝ) / 2) ^ (1 / 33 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 33)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  filter_upwards [decay, grow.eventually_ge_atTop (6752 / c)] with k smaller large
  intro r hr half
  apply le_of_mul_le_mul_right _ ((by positivity : (0 : ℝ) < 6752 / c).trans_le large)
  apply (smaller r hr half).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp large)
    ((Real.sqrt_nonneg _).trans (le_max_left ..))

end SquarePacking.WastedSpace.NonintegerOptima
