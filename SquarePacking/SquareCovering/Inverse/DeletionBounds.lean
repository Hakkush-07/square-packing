module

public import SquarePacking.SquareCovering.Attainment
public import SquarePacking.SquareCovering.Inverse.DeletionScale
public import SquarePacking.SquareCovering.Profile.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds at a prescribed count below an integer square -/

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace SquarePacking.SquareCovering

namespace Inverse

variable {k n : ℕ} {m L : ℝ}

private theorem below_integer (hk : 1 ≤ (k : ℝ)) (lo : (k : ℝ) - 1 < L) (hi : L ≤ k) :
    (⌈L⌉₊ : ℝ) = k := by
  have h : 1 ≤ k := by exact_mod_cast hk
  have ceil : ⌈L⌉₊ = k := by
    apply (Nat.ceil_eq_iff (by omega : k ≠ 0)).mpr
    rw [Nat.cast_sub h, Nat.cast_one]
    exact ⟨lo, hi⟩
  rw [ceil]

/-- Once the board has lost m units of area, the shortfall from k
is at least m/(2k). The grid term also dominates the required scale. -/
private theorem forced (hk : 2 ≤ (k : ℝ)) (hm : (k : ℝ) ^ (3 / 8 : ℝ) ≤ m)
    (lo : (k : ℝ) - 1 < L) (hi : L ≤ k) (loss : m ≤ (k : ℝ) ^ 2 - L ^ 2) :
    deletionScale k m ≤ 4 * profile L := by
  have one : 1 ≤ (k : ℝ) := by linarith
  have pl : 0 ≤ L := by linarith
  have pd := sub_nonneg.mpr hi
  have pm := (Real.rpow_pos_of_pos (zero_lt_one.trans_le one) _).le.trans hm
  have a : (k : ℝ) ≤ 2 * L := by linarith
  have b : m ≤ 2 ^ 2 * (L * (k - L)) := by
    nlinarith only [loss, mul_le_mul_of_nonneg_right a pd, mul_nonneg pl pd]
  rw [profile, below_integer one lo hi, profile_form pl pd, mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min ((scale_le_count one hm).trans (by linarith only [b])) ?_
  exact (rescale (by norm_num : (1 : ℝ) ≤ 2) pl (mul_nonneg pl pd) (Nat.cast_nonneg _)
    pm a b).trans (mul_le_mul_of_nonneg_right (by norm_num) (scale_nonneg pl (mul_nonneg pl pd)))

theorem deletion_lower :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ} {m : ℝ}, 2 ≤ (k : ℝ) → (k : ℝ) ^ (3 / 8 : ℝ) ≤ m →
      m ≤ k → (n : ℝ) = (k : ℝ) ^ 2 - m →
      deletionScale k m ≤ C * ((n : ℝ) - side ⊤ n ^ 2) := by
  obtain ⟨C, pc, bound⟩ := profile_lower
  refine ⟨4 * C + 2, by positivity, ?_⟩
  intro k n m hk hm mk count
  have one : 1 ≤ (k : ℝ) := by linarith
  have pm := (Real.rpow_pos_of_pos (zero_lt_one.trans_le one) _).trans_le hm
  have ps := side_nonneg ⊤ n
  have area := (Real.le_sqrt ps (Nat.cast_nonneg n)).mp (side_le_sqrt ⊤ n)
  have nn := sub_nonneg.mpr area
  rcases le_or_gt (side ⊤ n) ((k : ℝ) - 1) with small | large
  · have loss := pow_le_pow_left₀ ps small 2
    linarith only [scale_le_count one hm, loss, hk, mk, count, mul_nonneg pc.le nn]
  have hi : side ⊤ n ≤ k := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (Nat.cast_nonneg _) (by linarith only [area, count, pm])
  have need := forced hk hm large hi (by linarith only [area, count])
  have big : 1 ≤ side ⊤ n := by linarith
  have fits : (number ⊤ (side ⊤ n) : ℝ) ≤ n := by
    exact_mod_cast (number_le_iff_le_side le_top (zero_lt_one.trans_le big)).mpr le_rfl
  have low := bound (b := ⊤) le_top big
  rw [excess] at low
  linarith only [need, low, mul_le_mul_of_nonneg_left fits pc.le, nn]

-- A single choice of constants works for the full count range. The
-- comparison parameter m can exceed the actual number of saved tiles.
theorem deletion_upper (hk : 10 ^ 80 + 1 ≤ (k : ℝ)) (hm : (k : ℝ) ^ (3 / 8 : ℝ) ≤ m)
    (mk : m ≤ k) (count : (k : ℝ) ^ 2 - m ≤ n) (lt : (n : ℝ) < (k : ℝ) ^ 2) :
    (k : ℝ) * (√(n : ℝ) - side ⊤ n) ≤ 10 ^ 27 * deletionScale k m := by
  let F := deletionScale k m
  let L := √(n : ℝ) - 10 ^ 27 * F / k
  have one : 1 ≤ (k : ℝ) := by linarith only [hk]
  have pk := zero_lt_one.trans_le one
  have pm := (Real.rpow_pos_of_pos pk _).le.trans hm
  have pf : 0 ≤ F := scale_nonneg pk.le pm
  have fm : F ≤ m := scale_le_count one hm
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have root := Real.sqrt_nonneg (n : ℝ)
  have top : √(n : ℝ) < k := (Real.sqrt_lt (Nat.cast_nonneg _) pk.le).mpr lt
  have grid : (k : ℝ) - 1 ≤ side ⊤ n := by
    have h : 1 ≤ k := by exact_mod_cast one
    have b : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ n := by
      rw [Nat.cast_sub h, Nat.cast_one]
      linarith only [count, one, mk]
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub h, ← side_sq le_top]
    exact side_mono _ (by exact_mod_cast b)
  have move : (k : ℝ) * (√(n : ℝ) - L) = 10 ^ 27 * F := by
    rw [show √(n : ℝ) - L = 10 ^ 27 * F / k from sub_sub_cancel .., mul_div_cancel₀ _ pk.ne']
  suffices ok : L ≤ side ⊤ n by
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left ok _) pk.le).trans_eq move
  rcases le_or_gt L ((k : ℝ) - 1) with h | lo
  · exact h.trans grid
  have big : 10 ^ 80 ≤ L := by linarith only [lo, hk]
  have pl : 0 ≤ L := by linarith only [big]
  have cut : L ≤ √(n : ℝ) := sub_le_self _ (by positivity)
  have hi := cut.trans top.le
  have pd := sub_nonneg.mpr hi
  have size : (k : ℝ) * (k - √(n : ℝ)) ≤ m := by
    nlinarith only [sq, count, mul_nonneg root (sub_nonneg.mpr top.le)]
  have limited : L * (k - L) ≤ (10 ^ 14) ^ 2 * m := by
    linarith only [mul_le_mul_of_nonneg_right hi pd, size, move, fm, pm]
  have upper : profile L ≤ 10 ^ 14 * F := by
    rw [profile, below_integer one lo hi, profile_form pl pd]
    exact (min_le_right ..).trans (rescale (by norm_num) pk.le pm pl (mul_nonneg pl pd)
      (by linarith only [hi, pk]) limited)
  have saved : 10 ^ 27 * F ≤ (n : ℝ) - L ^ 2 := by
    have b : (k : ℝ) ≤ √(n : ℝ) + L := by linarith only [cut, lo, hk]
    nlinarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr cut), move, sq]
  have price := profile_upper big
  rw [excess] at price
  have fits : (number ⊤ L : ℝ) ≤ n := by linarith only [price, upper, saved, pf]
  exact (number_le_iff_le_side le_top (by linarith only [big])).mp (by exact_mod_cast fits)

end Inverse

end SquarePacking.SquareCovering
