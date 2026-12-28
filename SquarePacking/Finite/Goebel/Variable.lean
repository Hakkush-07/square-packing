module

public import SquarePacking.Finite.Goebel.Assembly
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the height of the two bands

For target area (k+y)² the scale D can run from 1-y to 1. Taking about
D t²/2 levels balances the tilt against the loss at the ends of the bands.
The correction in the test sine pays for rounding the level count up.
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

private theorem calibrated_test {t r D u z q H : ℝ} (du : D * u = r) (dp : 0 < D)
    (tz : t * z = 2 - u) (qp : 0 < q) (lo : D * t ^ 2 / 2 ≤ q)
    (side : q - H + z < D - r) :
    q ^ 2 * (1 - z ^ 2) < (H - z) ^ 2 := by
  have id : t ^ 2 * z ^ 2 = (2 - u) ^ 2 := by rw [← mul_pow, tz]
  have h : q - H + z < q * z ^ 2 / 2 := by
    linarith only [side, du, mul_le_mul_of_nonneg_right lo (sq_nonneg z),
      congrArg (fun v => D * v) id, mul_nonneg dp.le (sq_nonneg u)]
  linarith only [mul_lt_mul_of_pos_left h qp, sq_nonneg (q - H + z)]

private theorem calibrated_cost {t r D u z s q : ℝ} (tr : t * r = 1)
    (ht : 3 < t) (du : D * u = r) (dp : 0 < D) (dl : D ≤ 1) (ul : u < 1 / 3)
    (tz : t * z = 2 - u) (zl : z < 1) (qp : 0 < q) (hi : q < D * t ^ 2 / 2 + 1)
    (small : 3 * q ≤ D * t ^ 3) (sp : 0 < s) (sz : s < z) :
    D * t ^ 3 * s + q * (2 + s - 2 * s ^ 2) < 3 * D * t ^ 2 - 1 := by
  have mono : 0 ≤ D * t ^ 3 + q * (1 - 2 * s - 2 * z) := by
    linarith only [small, mul_nonneg qp.le (show 0 ≤ 4 - 2 * s - 2 * z by linarith)]
  have pos : 0 ≤ 2 + z - 2 * z ^ 2 := by nlinarith
  have id : t ^ 2 * z ^ 2 = (2 - u) ^ 2 := by rw [← mul_pow, tz]
  have id' : D * t ^ 3 * z = 2 * D * t ^ 2 - t := by
    linear_combination D * t ^ 2 * tz - t ^ 2 * du - t * tr
  have ttz : D * t ^ 2 * z = 2 * D * t - 1 := by
    linear_combination D * t * tz - t * du - tr
  have margin : 25 / 9 < D * t ^ 2 * z ^ 2 + (1 - D) * t := by
    linarith only [congrArg (fun v => D * v) id,
      mul_lt_mul_of_pos_left (show 25 / 9 < (2 - u) ^ 2 by nlinarith) dp,
      mul_nonneg (sub_nonneg.mpr dl) (show 0 ≤ t - 25 / 9 by linarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr sz.le) mono, mul_le_mul_of_nonneg_right hi.le pos,
    sq_nonneg (z - 1 / 4), id', margin, ttz]

private theorem choose_stacks {y t r D h : ℝ} (tr : t * r = 1) (rp : 0 < r)
    (left : 0 ≤ y) (right : y + 3 * r < 1) (dist : 1 - y ≤ D) (dl : D ≤ 1)
    (lower : y + 3 * r - r ^ 2 * (r / D) ≤ h) (hl : h < 1) :
    let q := (⌈D * t ^ 2 / 2⌉₊ : ℝ)
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ s < 2 * r ∧
      c ^ 2 + s ^ 2 = 1 ∧ q * c + s = q - 1 + h ∧
      ∀ k : ℕ, D * t ^ 3 ≤ 2 * (k + y) →
        Fits {0, arccos c} (box (k + h) (k + h)) (((k : ℝ) + y) ^ 2) := by
  intro q
  have dp : 0 < D := by linarith
  have rb : r < 1 / 3 := by linarith
  have ht : 3 < t := by nlinarith
  let u := r / D
  have up : 0 < u := div_pos rp dp
  have ul : u < 1 / 3 := (div_lt_iff₀ dp).mpr (by linarith)
  have du : D * u = r := mul_div_cancel₀ _ dp.ne'
  have eps : r ^ 2 * u < r * u := mul_lt_mul_of_pos_right (by nlinarith) up
  have hdef : y + 3 * r - r ^ 2 * u ≤ h := lower
  have hp : y < h := by
    linarith only [hdef, eps, rp, mul_lt_mul_of_pos_left ul rp]
  have lo : D * t ^ 2 / 2 ≤ q := Nat.le_ceil _
  have hi : q < D * t ^ 2 / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have dt : 3 < D * t := by
    linarith only [tr, mul_lt_mul_of_pos_right (show 3 * r < D by linarith)
      (show 0 < t by linarith)]
  have dt2 : 9 < D * t ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr dt) (sub_pos.mpr ht), dt, ht]
  have big : 2 * q + 1 < D * t ^ 3 / 2 := by
    linarith only [dt2, hi, mul_pos (sub_pos.mpr ht) (show 0 < D * t ^ 2 by linarith)]
  have qp : 0 < q := by linarith
  let H := q - 1 + h
  let z := (2 - u) * r
  have tz : t * z = 2 - u := by unfold z; linear_combination (2 - u) * tr
  have zp : 0 < z := mul_pos (by linarith) rp
  have zr : z < 2 * r := mul_lt_mul_of_pos_right (by linarith) rp
  have zl : z < 1 := by linarith
  have low : z < H := by unfold H; linarith
  have high : H < q := by unfold H; linarith
  have side : q - H + z < D - r := by unfold H z; linarith only [eps, hdef, dist]
  obtain ⟨c, s, cp, sp, sz, unit, wall⟩ :=
    tilt qp zp low high (calibrated_test du dp tz qp lo side)
  have cp' : c ≤ 1 := by nlinarith only [unit, sq_nonneg s]
  refine ⟨c, s, cp, sp, sz.trans zr, unit, wall, ?_⟩
  intro k cube
  let n := ⌈D * t ^ 2 / 2⌉₊
  let a := k + 1 - n
  have sub : n ≤ k + 1 := by
    have e : (n : ℝ) ≤ (k : ℝ) + 1 := by
      change q ≤ _
      linarith only [qp, big, cube, right, rp]
    exact_mod_cast e
  have ca : (a : ℝ) = k + 1 - q := by simp [a, Nat.cast_sub sub, q, n]
  have wide : c + (n : ℝ) * s ≤ a := by
    change c + q * s ≤ a
    linarith only [ca, big, cube, right, rp, cp', mul_le_of_le_one_right qp.le (sz.le.trans zl.le)]
  have height : (n : ℝ) * c + s = k + h - a := by
    change q * c + s = _
    unfold H at wall
    linarith only [wall, ca]
  apply (square cp sp unit height wide).lower
  have bound := calibrated_cost tr ht du dp dl ul tz zl qp hi (by linarith) sp sz
  have slack : 0 ≤ h - y - s := by
    linarith only [hdef, eps, rp, sz, zr, mul_lt_mul_of_pos_left ul rp]
  have save : D * t ^ 3 * (r ^ 2 * u) = 1 := by
    linear_combination t ^ 3 * r ^ 2 * du + ((t * r) ^ 2 + t * r + 1) * tr
  have budget : 3 * D * t ^ 2 - 1 ≤ D * t ^ 3 * (h - y) := by
    linarith only [save, congrArg (fun v => 3 * D * t ^ 2 * v) tr,
      mul_le_mul_of_nonneg_left hdef (show 0 ≤ D * t ^ 3 by positivity)]
  change _ ≤ _ - q * _
  linarith only [bound, budget, mul_le_mul_of_nonneg_right cube slack, sq_nonneg (h - y - s),
    mul_nonneg (mul_nonneg qp.le sp.le) (sub_nonneg.mpr cp')]

/-- At every integer translate with 2(k+y) ≥ (1-y)t³ the same two orientations
suffice for area (k + y)², with explicit offset y + 3 / t - 1 / ((1 - y)t³). -/
theorem calibrated_stacks {y t r : ℝ} (tr : t * r = 1) (rp : 0 < r)
    (left : 0 ≤ y) (right : y + 3 * r < 1) :
    let D := 1 - y
    let h := y + 3 * r - r ^ 2 * (r / D)
    let q := (⌈D * t ^ 2 / 2⌉₊ : ℝ)
    y < h ∧ h < y + 3 * r ∧ ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ s < 2 * r ∧
      c ^ 2 + s ^ 2 = 1 ∧ q * c + s = q - 1 + h ∧
      ∀ k : ℕ, D * t ^ 3 ≤ 2 * (k + y) →
        Fits {0, arccos c} (box (k + h) (k + h)) (((k : ℝ) + y) ^ 2) := by
  intro D h q
  have dp : 0 < D := by unfold D; linarith
  have dl : D ≤ 1 := by unfold D; linarith
  have ul : r / D < 1 / 3 := (div_lt_iff₀ dp).mpr (by unfold D; linarith)
  have eps : r ^ 2 * (r / D) < 3 * r := by
    nlinarith [mul_lt_mul_of_pos_left ul (sq_pos_of_pos rp)]
  have hl : h < y + 3 * r := sub_lt_self _ (by positivity)
  refine ⟨by unfold h; linarith, hl, ?_⟩
  exact choose_stacks tr rp left right (D := D) le_rfl dl le_rfl (hl.trans right)

/-- Choose the stack parameters before the integer part m. Only the
upright core grows when the target side is translated by an integer. -/
theorem common_stacks {y t r : ℝ} (tr : t * r = 1) (rp : 0 < r)
    (left : 0 ≤ y) (right : y + 3 * r < 1) :
    let q := (⌈t ^ 2 / 2⌉₊ : ℝ)
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧ q * c + s = q - 1 + (y + 3 * r) ∧
      ∀ m : ℕ, t ^ 3 ≤ 2 * (m + y) →
        Fits {0, arccos c} (box (m + y + 3 * r) (m + y + 3 * r)) (((m : ℝ) + y) ^ 2) := by
  have eps : y + 3 * r - r ^ 2 * (r / 1) ≤ y + 3 * r := sub_le_self _ (by positivity)
  obtain ⟨c, s, cp, sp, _, unit, wall, fit⟩ :=
    choose_stacks tr rp left right (by linarith : 1 - y ≤ 1) le_rfl eps right
  simp only [one_mul] at wall fit
  exact ⟨c, s, cp, sp, unit, wall, by simpa only [add_assoc] using fit⟩

/-- When the next grid is too large, fill the gap with stacks of variable height. -/
theorem variable_stacks {x t r : ℝ} {m : ℕ} (cube : t ^ 3 = 2 * x)
    (tr : t * r = 1) (rp : 0 < r) (left : (m : ℝ) ≤ x) (right : x + 3 * r < m + 1) :
    ∃ β : ℝ, Fits {0, β} (box (x + 3 * r) (x + 3 * r)) (x ^ 2) := by
  obtain ⟨c, _, _, _, _, _, pack⟩ :=
    common_stacks tr rp (sub_nonneg.mpr left) (by linarith)
  exact ⟨arccos c, by simpa using pack m (by linarith)⟩

end SquarePacking.Goebel.Bands
