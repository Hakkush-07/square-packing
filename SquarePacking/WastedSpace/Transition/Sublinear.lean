module

public import SquarePacking.WastedSpace.Transition.Beyond
import SquarePacking.WastedSpace.OrientationThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The excess over the area side for sublinear counts -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Filter FourAngles NonintegerOptima Real
open scoped Topology

/-- At sublinear counts the excess over the integer tends to zero,
even when the excess on the critical scale diverges. -/
theorem shift_of_sublinear {m : ℕ → ℕ} (pos : ∀ᶠ k in atTop, 1 ≤ m k)
    (sub : Tendsto (fun k => (m k : ℝ) / k) atTop (𝓝 0)) :
    Tendsto (fun k => minimumSide (k ^ 2 + m k) - k) atTop (𝓝 0) := by
  obtain ⟨C,_,up⟩ := minimumSide_extra_upper
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have small := (tiny.add sub).const_mul C
  rw [add_zero,mul_zero] at small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small ?_ ?_
  · exact Eventually.of_forall fun k => sub_nonneg.mpr
      ((minimumSide_sq k).symm.le.trans (minimumSide_mono (Nat.le_add_right _ _)))
  filter_upwards [eventually_ge_atTop 1,pos,sub.eventually_le_const zero_lt_one] with k hk h le
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  exact up k (m k) hk h (by exact_mod_cast (div_le_one kp).mp le)

theorem scaled_side_upper {k n : ℕ} (hk : 1 ≤ k) (hn : k ^ 2 ≤ n) :
    (k : ℝ) ^ (2 / 5 : ℝ) * (CompressionAngles.side 4 n - √n) ≤
      sideCoefficient + 610000 * (k : ℝ) ^ (-(1 / 20) : ℝ) := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  apply (mul_le_mul_of_nonneg_left (area_gap hk hn)
    (by positivity : 0 ≤ (k : ℝ) ^ (2/5 : ℝ))).trans_eq
  rw [mul_add, mul_div_cancel₀ _ (by positivity : (k : ℝ) ^ (2/5 : ℝ) ≠ 0),
    ← mul_div_assoc,mul_comm _ (610000 : ℝ),mul_div_assoc,← rpow_sub kp]
  norm_num

/-- Factor the waste at an optimal packing. The sum of its side and
the area side is at most 2(k+1) once the shift is small. -/
theorem scaled_side_lower {b : ℝ} (hb : b < sideCoefficient) :
    ∃ a > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ^ 2 < n →
      minimumSide n - k ≤ a → b < (k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide n - √n) := by
  have gap := sub_pos.mpr hb
  obtain ⟨a,pa,lower⟩ := small_extra_lower gap
  refine ⟨min a 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,lower,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (2 * b / (sideCoefficient - b)))] with k hk price big
  intro n hn hs
  obtain ⟨small,one⟩ := le_min_iff.mp hs
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : 0 ≤ minimumSide n - k := sub_nonneg.mpr (by simpa using minimumSide_mono hn.le)
  have test := price hn hr small
  rw [add_sub_cancel] at test
  obtain ⟨pos,⟨P⟩⟩ := minimumSide_attained n
  have bound : (sideCoefficient + b) * (k : ℝ) ^ (3 / 5 : ℝ) ≤ P.waste :=
    (le_div_iff₀ (by positivity)).mp (by linarith only [test P])
  have root : √n ≤ minimumSide n := sqrt_le_iff.mpr ⟨pos,minimum_area n⟩
  have cost : P.waste ≤ (minimumSide n - √n) * (2 * (k + 1 : ℝ)) := by
    rw [Packing.waste,Fintype.card_fin]
    linarith only [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left (show minimumSide n + √n ≤ 2 * (k + 1 : ℝ) by
        linarith only [root,one]) (sub_nonneg.mpr root)]
  have scaled := mul_le_mul_of_nonneg_left (bound.trans cost)
    (by positivity : 0 ≤ (k : ℝ) ^ (2 / 5 : ℝ))
  rw [mul_left_comm, ← rpow_add kp,show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num,rpow_one] at scaled
  by_contra! cheap
  linarith only [scaled,mul_le_mul_of_nonneg_right cheap
    (by positivity : 0 ≤ 2 * (k + 1 : ℝ)), (div_lt_iff₀ gap).mp big]

variable {m : ℕ → ℕ}

/-- Compare the optimal side directly with the area side. The two
bounds hold for every eventually positive sublinear sequence. -/
theorem sublinear_limits (pos : ∀ᶠ k in atTop, 1 ≤ m k)
    (sub : Tendsto (fun k => (m k : ℝ) / k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) *
      (minimumSide (k ^ 2 + m k) - √(↑(k ^ 2 + m k) : ℝ))) atTop (𝓝 sideCoefficient) ∧
    Tendsto (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) *
      (CompressionAngles.side 4 (k ^ 2 + m k) - √(↑(k ^ 2 + m k) : ℝ)))
        atTop (𝓝 sideCoefficient) := by
  have shift := shift_of_sublinear pos sub
  have lo : ∀ b < sideCoefficient, ∀ᶠ k : ℕ in atTop, b < (k : ℝ) ^ (2 / 5 : ℝ) *
      (minimumSide (k ^ 2 + m k) - √(↑(k ^ 2 + m k) : ℝ)) := by
    intro b hb
    obtain ⟨a,pa,bound⟩ := scaled_side_lower hb
    filter_upwards [pos,shift.eventually_le_const pa,bound] with k h small low
    exact low _ (Nat.lt_add_of_pos_right h) small
  have hi : ∀ b > sideCoefficient, ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (2 / 5 : ℝ) *
      (CompressionAngles.side 4 (k ^ 2 + m k) - √(↑(k ^ 2 + m k) : ℝ)) < b := by
    intro b hb
    have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have bound := (tiny.const_mul 610000).const_add sideCoefficient
    rw [mul_zero,add_zero] at bound
    filter_upwards [eventually_ge_atTop 1,bound.eventually_lt_const hb] with k hk up
    exact (scaled_side_upper hk (Nat.le_add_right _ _)).trans_lt up
  have cmp (k : ℕ) := mul_le_mul_of_nonneg_left (sub_le_sub
    (minimum_le (by decide : 1 ≤ 4) (k ^ 2 + m k)) (le_refl (√(↑(k ^ 2 + m k) : ℝ))))
    (by positivity : 0 ≤ (k : ℝ) ^ (2 / 5 : ℝ))
  exact ⟨tendsto_order.mpr ⟨lo,fun b hb => (hi b hb).mono fun k h => (cmp k).trans_lt h⟩,
    tendsto_order.mpr ⟨fun b hb => (lo b hb).mono fun k h => h.trans_le (cmp k),hi⟩⟩

/-- On the scale of the waste, the extra area adds b/2 to the
coefficient measured from the integer side. This includes b = 0. -/
theorem count_limits {b : ℝ} (pos : ∀ᶠ k in atTop, 1 ≤ m k)
    (scale : Tendsto (fun k => (m k : ℝ) / (k : ℝ) ^ (3 / 5 : ℝ)) atTop (𝓝 b)) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide (k ^ 2 + m k) - k))
      atTop (𝓝 (sideCoefficient + b / 2)) ∧
    Tendsto (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) * (CompressionAngles.side 4 (k ^ 2 + m k) - k))
      atTop (𝓝 (sideCoefficient + b / 2)) := by
  have sub : Tendsto (fun k => (m k : ℝ) / k) atTop (𝓝 0) := by
    have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have prod := scale.mul tiny
    rw [mul_zero] at prod
    apply prod.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have kp : 0 < (k : ℝ) := by exact_mod_cast hk
    rw [Function.comp_apply,rpow_neg kp.le,← div_eq_mul_inv,← div_mul_eq_div_div,
      ← rpow_add kp,show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num,rpow_one]
  let x (k : ℕ) := √(↑(k ^ 2 + m k) : ℝ)
  have area (k : ℕ) : x k ^ 2 = (k : ℝ) ^ 2 + m k := by
    unfold x
    rw [sq_sqrt (by positivity)]
    push_cast
    rfl
  have shift : Tendsto (fun k : ℕ => x k - k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (shift_of_sublinear pos sub) ?_ ?_
    · intro k
      apply sub_nonneg.mpr
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (sqrt_nonneg _)
      rw [area]
      exact le_add_of_nonneg_right (by positivity)
    intro k
    exact sub_le_sub (sqrt_le_iff.mpr ⟨(minimumSide_attained _).1,minimum_area _⟩) le_rfl
  have limit : Tendsto (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) * (x k - k)) atTop
      (𝓝 (b / 2)) := by
    have tiny := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have den := (shift.mul tiny).const_add 2
    rw [mul_zero,add_zero] at den
    apply (scale.div den (by norm_num)).congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have kp : 0 < (k : ℝ) := by exact_mod_cast hk
    have xp : 0 ≤ x k := sqrt_nonneg _
    have fact : (m k : ℝ) = (x k - k) * (x k + k) := by linarith only [area k]
    have powers : (k : ℝ) ^ (2 / 5 : ℝ) * (k : ℝ) ^ (3 / 5 : ℝ) = k := by
      rw [← rpow_add kp,show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num,rpow_one]
    rw [Pi.div_apply,Function.comp_apply,← div_eq_mul_inv,show 2 + (x k - k) / (k : ℝ) =
      (x k + k) / (k : ℝ) by field_simp; ring,fact]
    field_simp
    linarith only [congrArg (fun y : ℝ => y * (x k - k)) powers]
  obtain ⟨lo,hi⟩ := sublinear_limits pos sub
  constructor
  · apply (lo.add limit).congr
    intro k
    dsimp only [x]
    ring
  · apply (hi.add limit).congr
    intro k
    dsimp only [x]
    ring

end SquarePacking.WastedSpace.Transition
