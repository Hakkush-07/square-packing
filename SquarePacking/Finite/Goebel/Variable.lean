module

public import SquarePacking.Finite.Goebel.Assembly
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the height of the two bands

For a desired area x², set t³ = 2x and r = 1/t. About t²/2 levels
balance the cost of the tilt against the loss at the ends of the bands.
The correction in the test sine 2r - r² absorbs rounding the height up.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

open Real WastedSpace.Staircase

/-- Both comparisons at fifteen levels use this same packing at the mean count. -/
theorem fifteen {m : ℕ} {y c s : ℝ} (hm : 100 ≤ (m : ℝ)) (cp : 0 < c) (sp : 0 < s)
    (unit : c ^ 2 + s ^ 2 = 1) (height : 15 * c + s = 14 + y) :
    Fits {0, arccos c} (box (m + y) (m + y)) ((m : ℝ) ^ 2 + excess m y c s) := by
  have ca : ((m - 14 : ℕ) : ℝ) = m - 14 := by
    rw [Nat.cast_sub (show 14 ≤ m by exact_mod_cast (show (14 : ℝ) ≤ m by linarith))]
    norm_num
  have cp' : c ≤ 1 := by nlinarith [sq_nonneg s]
  have sl : s ≤ 1 := by nlinarith [sq_nonneg c]
  apply (square (L := m + y) (a := m - 14) (q := 15) cp sp unit
    (by rw [ca]; norm_num; linarith) (by rw [ca]; norm_num; linarith)).lower
  push_cast
  unfold excess
  exact le_of_eq (by linear_combination -s * height)

/-- The fixed fifteen-level construction, with strict slack in the side. -/
theorem improve_fits {m : ℕ} {x d : ℝ} (hm : 100 ≤ (m : ℝ)) (hx : 1 / 2 < x)
    (hx' : x < 1) (hd : d < (2 * x - 1) * m + 1 / 2) :
    ∃ y β : ℝ, 1 / 2 < y ∧ y < x ∧ Fits {0, β} (box (m + y) (m + y)) ((m : ℝ) ^ 2 + d) := by
  obtain ⟨y, c, s, lo, hi, cp, sp, -, unit, height, count⟩ := improve hm hx hx' hd
  exact ⟨y, arccos c, lo, hi,
    (fifteen hm cp sp unit height).lower (add_le_add_right count.le _)⟩

private theorem test_sine {t r z q H : ℝ} (rp : 0 < r)
    (defz : z = 2 * r - r ^ 2) (tz : t * z = 2 - r)
    (qp : 0 < q) (qlo : t ^ 2 / 2 ≤ q) (low : q - 1 + 3 * r ≤ H) :
    q ^ 2 * (1 - z ^ 2) < (H - z) ^ 2 := by
  have id : t ^ 2 * z ^ 2 = (2 - r) ^ 2 := by rw [← mul_pow, tz]
  have h : q - H + z < q * z ^ 2 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right qlo (sq_nonneg z), id, sq_pos_of_pos rp, low, defz]
  linarith only [mul_lt_mul_of_pos_left h qp, sq_nonneg (q - H + z)]

private theorem cost {t r z q s : ℝ} (tr : t * r = 1) (rb : r < 1 / 3)
    (tz : t * z = 2 - r) (zl : z < 1) (qp : 0 < q) (qhi : q < t ^ 2 / 2 + 1)
    (small : 3 * q ≤ t ^ 3) (sp : 0 < s) (sz : s < z) :
    t ^ 3 * s + q * (2 + s - 2 * s ^ 2) < 3 * t ^ 2 := by
  have mono : 0 ≤ t ^ 3 + q * (1 - 2 * s - 2 * z) := by
    linarith only [small, mul_nonneg qp.le (show 0 ≤ 4 - 2 * s - 2 * z by linarith)]
  have pos : 0 ≤ 2 + z - 2 * z ^ 2 := by nlinarith
  have id : t ^ 2 * z ^ 2 = (2 - r) ^ 2 := by rw [← mul_pow, tz]
  have id' : t ^ 3 * z = 2 * t ^ 2 - t := by linear_combination t ^ 2 * tz - t * tr
  have margin : (5 / 3) ^ 2 < (2 - r) ^ 2 := by nlinarith
  have ttz : t ^ 2 * z = 2 * t - 1 := by linear_combination t * tz - tr
  linarith only [mul_nonneg (sub_nonneg.mpr sz.le) mono, mul_le_mul_of_nonneg_right qhi.le pos,
    sq_nonneg (z - 1 / 4), id, id', margin, ttz]

/-- Choose the stack parameters before the integer part m. Only the
upright core grows when the target side is translated by an integer. -/
theorem common_stacks {y t r : ℝ} (tr : t * r = 1) (rp : 0 < r)
    (left : 0 ≤ y) (right : y + 3 * r < 1) :
    let q := (⌈t ^ 2 / 2⌉₊ : ℝ)
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧ q * c + s = q - 1 + (y + 3 * r) ∧
      ∀ m : ℕ, t ^ 3 ≤ 2 * (m + y) →
        Fits {0, arccos c} (box (m + y + 3 * r) (m + y + 3 * r)) (((m : ℝ) + y) ^ 2) := by
  have rb : r < 1 / 3 := by linarith
  have ht : 3 < t := by nlinarith
  let q := ⌈t ^ 2 / 2⌉₊
  have qlo : t ^ 2 / 2 ≤ q := Nat.le_ceil _
  have qhi : (q : ℝ) < t ^ 2 / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have big : 4 < (q : ℝ) := by nlinarith
  have qp : 0 < (q : ℝ) := by linarith
  let H := (q : ℝ) - 1 + (y + 3 * r)
  let z := 2 * r - r ^ 2
  have tz : t * z = 2 - r := by unfold z; linear_combination (2 - r) * tr
  have zp : 0 < z := by unfold z; nlinarith
  have zl : z < 1 := by unfold z; nlinarith
  have low : (q : ℝ) - 1 + 3 * r ≤ H := by unfold H; linarith
  have high : H < q := by unfold H; linarith
  obtain ⟨c, s, cp, sp, sz, unit, height⟩ :=
    tilt qp zp (by linarith : z < H) high (test_sine rp rfl tz qp qlo low)
  have cp' : c ≤ 1 := by nlinarith [sq_nonneg s]
  refine ⟨c, s, cp, sp, unit, height, ?_⟩
  intro m cube
  have small : 2 * (q : ℝ) + 1 < t ^ 3 / 2 := by
    linarith [mul_pos (sub_pos.mpr ht) (sq_pos_of_pos (show 0 < t by linarith)),
      show 9 < t ^ 2 by nlinarith]
  let a := m + 1 - q
  have sub : q ≤ m + 1 := by exact_mod_cast (show (q : ℝ) ≤ m + 1 by linarith)
  have ca : (a : ℝ) = m + 1 - q := by simp [a, Nat.cast_sub sub]
  have wide : c + q * s ≤ a := by
    linarith [mul_le_of_le_one_right qp.le (sz.le.trans zl.le)]
  have wall : (q : ℝ) * c + s = m + y + 3 * r - a := by rw [height]; unfold H; linarith
  apply (square cp sp unit wall wide).lower
  have bound := cost tr rb tz zl qp qhi (by linarith) sp sz
  have slack : 0 ≤ 3 * r - s := by unfold z at sz; nlinarith
  linarith only [bound, mul_le_mul_of_nonneg_right cube slack,
    congrArg (fun u : ℝ => 3 * t ^ 2 * u) tr, sq_nonneg (3 * r - s),
    mul_nonneg (mul_nonneg qp.le sp.le) (sub_nonneg.mpr cp')]

/-- When the next grid is too large, fill the gap with stacks of variable height. -/
theorem variable_stacks {x t r : ℝ} {m : ℕ} (cube : t ^ 3 = 2 * x)
    (tr : t * r = 1) (rp : 0 < r) (left : (m : ℝ) ≤ x) (right : x + 3 * r < m + 1) :
    ∃ β : ℝ, Fits {0, β} (box (x + 3 * r) (x + 3 * r)) (x ^ 2) := by
  obtain ⟨c, _, _, _, _, _, pack⟩ :=
    common_stacks tr rp (sub_nonneg.mpr left) (by linarith)
  exact ⟨arccos c, by simpa using pack m (by linarith)⟩

end SquarePacking.Goebel.Bands
