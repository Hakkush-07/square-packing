module

public import SquarePacking.Finite.Goebel.Composition
public import SquarePacking.Finite.Goebel.Variable
public import SquarePacking.WastedSpace.NonintegerOptima.Sides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Upper bounds for a prescribed number of squares

The two-band bounds use an upright grid and at most one other orientation.
The bound with three orientations uses the uniform staircase estimate.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel

open Real WastedSpace WastedSpace.Staircase WastedSpace.CompressionAngles
open WastedSpace.NonintegerOptima

/-- Discard surplus squares without enlarging the orientation set. -/
theorem fit_side {n : ℕ} {β L : ℝ} (hl : 0 ≤ L)
    (fit : Fits {0, β} (box L L) n) : side 2 n ≤ L := by
  classical
  apply side_le
  obtain ⟨P, ang⟩ := fit.toPackingExact
  refine ⟨hl, P, {orientation 0, orientation β},
    (Finset.card_insert_le ..).trans (by simp), fun i => ?_⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases ang i with e | e
  · exact Or.inl (congrArg orientation e)
  · exact Or.inr (congrArg orientation e)

/-- A packing using the upright direction and one free tilt, for every positive count. -/
theorem two_fits {n : ℕ} (hn : 0 < n) :
    let L := √n + 3 / (2 * √n) ^ (1 / 3 : ℝ)
    ∃ β : ℝ, Fits {0, β} (box L L) n := by
  let x := √n
  let t := (2 * x) ^ (1 / 3 : ℝ)
  let r := 1 / t
  have tp : 0 < t := by unfold t x; positivity
  have rp : 0 < r := by unfold r; positivity
  have tr : t * r = 1 := mul_one_div_cancel tp.ne'
  have cube : t ^ 3 = 2 * x := by
    simpa [t, one_div] using rpow_inv_natCast_pow (by unfold x; positivity : 0 ≤ 2 * x)
      (by decide : (3 : ℕ) ≠ 0)
  have sqx : x ^ 2 = n := sq_sqrt (Nat.cast_nonneg _)
  change ∃ β : ℝ, Fits {0, β} (box (x + 3 / t) (x + 3 / t)) n
  rw [show 3 / t = 3 * r by unfold r; ring, ← sqx]
  let m := ⌊x⌋₊
  have left : (m : ℝ) ≤ x := Nat.floor_le (sqrt_nonneg _)
  rcases lt_or_ge (x + 3 * r) (m + 1) with small | large
  · exact Bands.variable_stacks cube tr rp left small
  have k : x < ((m + 1 : ℕ) : ℝ) := by simpa [m] using Nat.lt_floor_add_one x
  have le : ((m + 1 : ℕ) : ℝ) ≤ x + 3 * r := by simpa using large
  refine ⟨0, (Fits.grid (by simp) (m + 1) (m + 1)).mono ?_ ?_⟩
  · exact fun _ h => ⟨h.1, h.2.1.trans_le le, h.2.2.1, h.2.2.2.trans_le le⟩
  · rw [sq]
    exact mul_self_le_mul_self (sqrt_nonneg _) k.le

/-- A two-orientation upper bound with no minimum size threshold. -/
theorem side_two {n : ℕ} (hn : 0 < n) :
    side 2 n ≤ √n + 3 / (2 * √n) ^ (1 / 3 : ℝ) := by
  obtain ⟨β, fit⟩ := two_fits hn
  exact fit_side (by positivity) fit

/-- An explicit cost for adding any number of tiles to a nonempty grid. -/
theorem above_grid {k : ℕ} (hk : 0 < k) (j : ℕ) :
    side 2 (k ^ 2 + j) ≤ k + j / (2 * (k : ℝ)) + 3 / (2 * (k : ℝ)) ^ (1 / 3 : ℝ) := by
  have kp : 0 < (k : ℝ) := by positivity
  let x := √(↑(k ^ 2 + j : ℕ) : ℝ)
  have xp : 0 ≤ x := sqrt_nonneg _
  have sqx : x ^ 2 = (k : ℝ) ^ 2 + j := by
    unfold x
    rw [sq_sqrt (by positivity)]
    push_cast
    rfl
  have left : (k : ℝ) ≤ x := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  apply (side_two (show 0 < k ^ 2 + j by positivity)).trans
  apply add_le_add
  · rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    change (x - k) * _ ≤ _
    linarith only [sqx, sq_nonneg (x - k)]
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left left (by norm_num)) (by norm_num))

/-- Fifteen levels give strict improvement over the area side plus one half. -/
theorem side_half {n : ℕ} (hn : 10000 ≤ n) : side 2 n < √n + 1 / 2 := by
  let x := √n
  let m := ⌊x⌋₊
  have sqx : x ^ 2 = n := sq_sqrt (Nat.cast_nonneg _)
  have xp : 0 ≤ x := sqrt_nonneg _
  have big : 100 ≤ x := by nlinarith [show (10000 : ℝ) ≤ n by exact_mod_cast hn]
  have hm : 100 ≤ (m : ℝ) := by
    exact_mod_cast (show 100 ≤ m from Nat.le_floor (by simpa using big))
  have left : (m : ℝ) ≤ x := Nat.floor_le xp
  have right : x < m + 1 := Nat.lt_floor_add_one x
  rcases le_or_gt n (m ^ 2) with few | many
  · exact (side_le (grid (by decide : 1 ≤ 2) few)).trans_lt (by change _ < x + _; linarith)
  by_cases next : (m : ℝ) + 1 < x + 1 / 2
  · have h : n ≤ (m + 1) ^ 2 := by
      exact_mod_cast (show (n : ℝ) ≤ ((m : ℝ) + 1) ^ 2 by nlinarith)
    exact (side_le (grid (by decide : 1 ≤ 2) h)).trans_lt (by simpa [x] using next)
  have mx : (m : ℝ) < x := by nlinarith [show (m : ℝ) ^ 2 < n by exact_mod_cast many]
  have upto : n ≤ m ^ 2 + m := by
    apply Nat.le_of_lt_succ
    exact_mod_cast (show (n : ℝ) < (m : ℝ) ^ 2 + m + 1 by nlinarith)
  have mid : x < m + 1 / 2 := by
    nlinarith [show (n : ℝ) ≤ (m : ℝ) ^ 2 + m by exact_mod_cast upto]
  have count : (n : ℝ) - m ^ 2 < (2 * (x - m + 1 / 2) - 1) * m + 1 / 2 := by
    nlinarith [mul_self_le_mul_self (sub_nonneg.mpr left) (show x - m ≤ 1 / 2 by linarith)]
  obtain ⟨y, β, lo, hi, fit⟩ := Bands.improve_fits hm (by linarith) (by linarith) count
  rw [add_sub_cancel] at fit
  exact (fit_side (by linarith) fit).trans_lt (by change _ < x + _; linarith)

private theorem three_large {n : ℕ} {x : ℝ} (sqx : x ^ 2 = n) (hx : 2000 ^ 5 ≤ x) :
    side 3 n ≤ x + 1000 / x ^ (2 / 5 : ℝ) := by
  have xp : 0 < x := by linarith
  let d := 1000 / x ^ (2 / 5 : ℝ)
  have dp : 0 < d := by unfold d; positivity
  have db : d ≤ 1000 := div_le_self (by norm_num)
    (one_le_rpow (by linarith) (by norm_num))
  have waste := three_orientation_upper (show 2000 ^ 5 ≤ x + d by linarith)
  have size : (x + d) ^ (3 / 5 : ℝ) ≤ 11 / 10 * x ^ (3 / 5 : ℝ) := by
    calc
      _ ≤ (11 / 10 * x) ^ (3 / 5 : ℝ) := rpow_le_rpow (by positivity)
        (by linarith) (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 11 / 10) xp.le]
        exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
          (by positivity)
  have area : x * d = 1000 * x ^ (3 / 5 : ℝ) := by
    unfold d
    rw [← mul_div_assoc, div_eq_iff (by positivity : x ^ (2 / 5 : ℝ) ≠ 0),
      mul_assoc, ← rpow_add xp]
    norm_num [mul_comm]
  refine side_le ⟨by positivity, packing_of_le_orientationPackingNumber ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  unfold orientationWaste at waste
  change (n : ℝ) ≤ orientationPackingNumber 3 (x + d)
  linarith only [sqx, waste, size, area, sq_nonneg d,
    show 0 ≤ x ^ (3 / 5 : ℝ) by positivity]

private theorem three_small {x : ℝ} (xp : 0 < x) (hx : x ≤ 2000 ^ 5) :
    3 / (2 * x) ^ (1 / 3 : ℝ) ≤ 1000 / x ^ (2 / 5 : ℝ) := by
  have low : x ^ (1 / 15 : ℝ) ≤ 13 := by
    calc
      _ ≤ ((13 : ℝ) ^ 15) ^ (1 / 15 : ℝ) :=
        rpow_le_rpow xp.le (hx.trans (by norm_num)) (by norm_num)
      _ = 13 := by rw [← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 13)]; norm_num
  have pow : x ^ (1 / 3 : ℝ) ≤ (2 * x) ^ (1 / 3 : ℝ) :=
    rpow_le_rpow xp.le (by linarith) (by norm_num)
  rw [show (2 / 5 : ℝ) = 1 / 15 + 1 / 3 by norm_num, rpow_add xp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc]
  exact mul_le_mul (by linarith) pow (by positivity) (by norm_num)

/-- Inverting the uniform three-orientation waste estimate, with the two-band
construction covering all smaller sizes. -/
theorem side_three {n : ℕ} (hn : 0 < n) :
    side 3 n ≤ √n + 1000 / (n : ℝ) ^ (1 / 5 : ℝ) := by
  have np : 0 < (n : ℝ) := by positivity
  have id : (n : ℝ) ^ (1 / 5 : ℝ) = (√n) ^ (2 / 5 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_mul np.le]; norm_num
  rw [id]
  rcases le_total (2000 ^ 5) (√n) with large | small
  · exact three_large (sq_sqrt np.le) large
  obtain ⟨hl, P, angles⟩ := side_attained (by decide : 1 ≤ 2) n
  have le : side 3 n ≤ side 2 n := side_le ⟨hl, P, angles.mono (by decide)⟩
  exact le.trans ((side_two hn).trans (add_le_add_right (three_small (by positivity) small) _))

/-- Extending the external o39 certificate by upright borders keeps the same
two orientations and beats the half-unit threshold at every grid size from 42. -/
theorem one_extra_from_42 {β : ℝ}
    (base : Fits {0, β} (box 42.488224 42.488224) 1765) {k : ℕ} (hk : 42 ≤ k) :
    Fits {0, β} (box (k + 0.488224) (k + 0.488224)) ((k : ℝ) ^ 2 + 1) ∧
      side 2 (k ^ 2 + 1) ≤ k + 0.488224 ∧ (k : ℝ) + 0.488224 < k + 1 / 2 := by
  have fit : Fits {0, β} (box (k + 0.488224) (k + 0.488224)) ((k : ℝ) ^ 2 + 1) := by
    apply Composition.extend (by simp) hk (by norm_num)
    convert base using 1 <;> norm_num
  refine ⟨fit, fit_side (β := β) (by positivity) ?_, by linarith⟩
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using fit

/-- A distance-sensitive bound for every tile count. At a square the grid
itself is exact. The gain over the unscaled cube root is strict off squares. -/
theorem side_two_calibrated {n : ℕ} (hn : 0 < n) :
    let X := √n
    let D := (⌊X⌋₊ : ℝ) + 1 - X
    side 2 n ≤ X + min D (3 / (2 * X / D) ^ (1 / 3 : ℝ)) := by
  intro X D
  let m := ⌊X⌋₊
  have xp : 0 < X := by unfold X; positivity
  have left : (m : ℝ) ≤ X := Nat.floor_le xp.le
  have right : X < m + 1 := Nat.lt_floor_add_one X
  have dp : 0 < D := sub_pos.mpr right
  have sqx : X ^ 2 = n := sq_sqrt (Nat.cast_nonneg _)
  let t := (2 * X / D) ^ (1 / 3 : ℝ)
  have tp : 0 < t := by unfold t; positivity
  have cube : t ^ 3 = 2 * X / D := by
    simpa [t, one_div] using rpow_inv_natCast_pow (by positivity : 0 ≤ 2 * X / D)
      (by decide : (3 : ℕ) ≠ 0)
  change side 2 n ≤ X + min D (3 / t)
  rcases le_or_gt D (3 / t) with gridcase | small
  · rw [min_eq_left gridcase]
    have few : n ≤ (m + 1) ^ 2 := by
      exact_mod_cast (show (n : ℝ) ≤ ((m : ℝ) + 1) ^ 2 by nlinarith)
    exact (side_le (grid (by decide : 1 ≤ 2) few)).trans
      (by change _ ≤ X + ((m : ℝ) + 1 - X); push_cast; linarith)
  rw [min_eq_right small.le]
  let y := X - m
  have de : 1 - y = D := by change 1 - (X - m) = (m : ℝ) + 1 - X; ring
  have yx : (m : ℝ) + y = X := by unfold y; ring
  have div : 3 * (1 / t) = 3 / t := by ring
  have st : y + 3 * (1 / t) < 1 := by linarith only [small, de, div]
  obtain ⟨hlo, hhi, c, s, _, _, _, _, _, fit⟩ :=
    Bands.calibrated_stacks (mul_one_div_cancel tp.ne') (by positivity) (sub_nonneg.mpr left) st
  have pack := fit m (by rw [de, cube, yx, mul_div_cancel₀ _ dp.ne'])
  rw [yx, sqx] at pack
  exact (fit_side (by linarith only [yx, hlo, xp]) pack).trans
    (by linarith only [hhi, div])

end SquarePacking.Goebel
