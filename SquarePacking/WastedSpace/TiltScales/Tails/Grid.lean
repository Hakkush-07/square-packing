module

public import SquarePacking.WastedSpace.TiltScales.Tails.Trim
public import SquarePacking.WastedSpace.TiltScales.Tails.Separate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The uniform choice of a side increment for one extra tile -/

@[expose] public section
noncomputable section

open Filter Set

namespace SquarePacking.WastedSpace.Tails

open Real

def extraSide (D : ℝ) (k : ℕ) := (k : ℝ) + D * (k : ℝ) ^ (-2 / 5 : ℝ)

/-- For every fixed D ≥ 2000 the area surplus covers the universal
construction cost, independently of the targets. -/
theorem extra_area_strong {D : ℝ} (hd : 2000 ≤ D) :
    ∀ᶠ k : ℕ in atTop, Regime 1 (extraSide D k) (k ^ 2 + 1) ∧
      3900 * cost (extraSide D k) ≤ extraSide D k ^ 2 - ↑(k ^ 2 + 1 : ℕ) ∧
      extraSide D k ^ 2 - ↑(k ^ 2 + 1 : ℕ) ≤ 2 * D * cost (extraSide D k) := by
  have dp : 0 < D := by linarith
  have sm := ((small (by norm_num : (0 : ℝ) < 2 / 5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul D
  filter_upwards [eventually_ge_atTop 100,
    sm.eventually (ge_mem_nhds (show D * 0 < 1 / 2 by norm_num))] with k hk hr
  have big : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have kp : (1 : ℝ) ≤ k := by linarith
  have kp' := zero_lt_one.trans_le kp
  let r := D * threshold k (2 / 5)
  let L := extraSide D k
  have e : L = k + r := by simp only [L,extraSide,r,threshold,neg_div]
  have rp : 0 < r := mul_pos dp (threshold_pos kp' _)
  have ru : r ≤ 1 / 2 := hr
  refine ⟨Or.inr ⟨k,r,e,by omega,Nat.lt_succ_self _,rp,ru⟩,?_⟩
  have kl : (k : ℝ) ≤ L := by rw [e]; linarith
  have lk : L ≤ 1.01 * k := by rw [e]; linarith
  have lo : cost k ≤ cost L := Real.rpow_le_rpow kp'.le kl (by norm_num)
  have hi : cost L ≤ 1.01 * cost k := by
    unfold cost
    apply le_trans (Real.rpow_le_rpow (kp'.le.trans kl) lk (by norm_num : (0 : ℝ) ≤ 3 / 5))
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1.01)
      (by norm_num : (3 / 5 : ℝ) ≤ 1)
  have one : 1 ≤ cost k := Real.one_le_rpow kp (by norm_num)
  have eq : (k : ℝ) * r = D * cost k := by
    unfold r threshold cost
    rw [mul_left_comm, mul_comm (k : ℝ), ← Real.rpow_add_one kp'.ne']
    norm_num
  have area : L ^ 2 - ↑(k ^ 2 + 1 : ℕ) = 2 * D * cost k + r ^ 2 - 1 := by
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,e]
    linarith only [eq]
  change 3900 * cost L ≤ L ^ 2 - _ ∧ L ^ 2 - _ ≤ 2 * D * cost L
  rw [area]
  exact ⟨by linarith [sq_nonneg r,mul_le_mul_of_nonneg_right hd (zero_le_one.trans one)],
    by linarith [pow_le_pow_left₀ rp.le ru 2,mul_le_mul_of_nonneg_left lo dp.le]⟩

theorem extra_area {D : ℝ} (hd : 2000 ≤ D) :
    ∀ᶠ k : ℕ in atTop, Regime 1 (extraSide D k) (k ^ 2 + 1) ∧
      1804 * cost (extraSide D k) ≤ extraSide D k ^ 2 - ↑(k ^ 2 + 1 : ℕ) ∧
      extraSide D k ^ 2 - ↑(k ^ 2 + 1 : ℕ) ≤ 2 * D * cost (extraSide D k) := by
  filter_upwards [extra_area_strong hd] with k h
  have pos : 0 ≤ D := by linarith
  have nn : 0 ≤ cost (extraSide D k) := by unfold cost extraSide; positivity
  exact ⟨h.1, by linarith [h.2.1], h.2.2⟩

theorem large_side {D : ℝ} (hd : 2000 ≤ D) : Tendsto (extraSide D) atTop atTop := by
  apply tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ)) _ tendsto_natCast_atTop_atTop
  intro k
  unfold extraSide
  have : 0 < D := by linarith
  exact le_add_of_nonneg_right (by positivity)

end SquarePacking.WastedSpace.Tails
