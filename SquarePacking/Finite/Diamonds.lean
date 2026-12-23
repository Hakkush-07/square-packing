module

public import SquarePacking.Finite.Goebel.Upper
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Numerical implications of the upright–diamond estimates

The geometric estimates on transitions, empty patches and periodic slits
are hypotheses here. The smaller packing follows from the two-band
construction. The near-grid estimate needs no geometric hypotheses.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Diamonds

/-- The two short ranges share a common bound for the ratio between
side and waste, after allowing for a half-fractional-part correction. -/
private theorem short {L x E a : ℝ} (hL : 32 ≤ L) (hx : x ≤ 1 / 10)
    (hE : 0 ≤ E) (pos : 0 < x)
    (ratio : 1 + a * x ≤ 2 * (2875 / 144) * x * (1 - x))
    (h : x * (1 - x) * (2 * L - x) ≤ (1 + a * x) * E) :
    L / 20 < E := by
  have t := mul_le_mul_of_nonneg_right ratio hE
  have b : 2 * L - x ≤ 2 * (2875 / 144) * E := by
    apply le_of_mul_le_mul_left _ (mul_pos pos (show 0 < 1 - x by linarith))
    linarith
  linarith

/-- The run and transition inequalities imply linear waste above the
fractional-part threshold. Vₛ counts only gaps of length at most 1/5. -/
theorem waste {L x E Y V Vₛ K : ℝ} (hL : 32 ≤ L) (hx : 1 / 33 < x)
    (hE : 0 ≤ E) (hY : 0 ≤ Y) (hK : 0 ≤ K)
    (lower : 4 * (x * L - E) ≤ x * V) (upper : V ≤ Vₛ + 10 * E)
    (pairs : Vₛ ≤ 2 / 5 * K) (patch : 96 / 1000 * K ≤ 4 * E)
    (slits : (96 / 1000 - 142 / 100 * x) * K ≤ 4 * Y)
    (runs : x * (1 - x) * (2 * L - x) ≤ E - Y + x * V / 2) :
    L / 20 < E := by
  have xp : 0 < x := by linarith
  have v : V ≤ 80 / 3 * E := by linarith
  have bound := mul_le_mul_of_nonneg_left v xp.le
  by_cases h : x ≤ 1 / 25
  · apply short (a := 5) hL (by linarith) hE xp
    · nlinarith [mul_nonneg (show 0 ≤ x - 1 / 33 by linarith)
        (show 0 ≤ 1 - 1 / 33 - x - 5 * 144 / 5750 by linarith)]
    · have pay : 2 * x * Vₛ ≤ 4 * Y := by
        linarith [mul_le_mul_of_nonneg_left pairs xp.le,
          mul_nonneg (show 0 ≤ 96 / 1000 - (142 / 100 + 4 / 5) * x by linarith) hK]
      linarith [mul_le_mul_of_nonneg_left upper xp.le]
  by_cases h' : x ≤ 1 / 10
  · apply short (a := 40 / 3) hL h' hE xp
    · nlinarith [mul_nonneg (show 0 ≤ x - 1 / 25 by linarith)
        (show 0 ≤ 1 - 1 / 25 - x - 40 / 3 * 144 / 5750 by linarith)]
    · linarith
  · have : L ≤ (10 + 20 / 3) * E := by
      apply le_of_mul_le_mul_left _ xp
      linarith [mul_nonneg (show 0 ≤ x - 1 / 10 by linarith) hE]
    linarith

/-- The mean of the two bands at side L-1/2000 beats every target
with waste greater than L/20. The upright core has side a. -/
theorem comparison {L x N : ℝ} (hL : 10 ^ 6 ≤ L) (hx : 1 / 33 < x) (hx' : x < 1)
    (hN : L / 20 < L ^ 2 - N) :
    let W := L - 1 / 2000
    let a := L - x - 7999
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ s < 16 / 1000 ∧ c ^ 2 + s ^ 2 = 1 ∧
      8000 * c + s = W - a ∧ N < W ^ 2 - (s * (W + a) + 16000 * (1 + s * c - s ^ 2)) := by
  intro W a
  have lo : 7999 < W - a := by dsimp [W, a]; linarith
  have hi : W - a < 8000 := by dsimp [W, a]; linarith
  obtain ⟨c, s, hc, hs, ht, unit, eq⟩ :=
    Goebel.Bands.tilt (n := 8000) (H := W - a) (t := 16 / 1000)
      (by norm_num) (by norm_num) (by linarith) hi
      (by nlinarith [sq_nonneg (W - a - 7999)])
  refine ⟨c, s, hc, hs, ht, unit, eq, ?_⟩
  have sc : s * c ≤ 16 / 1000 :=
    (mul_le_of_le_one_right hs.le (by linarith)).trans ht.le
  have size := mul_le_mul_of_nonneg_right ht.le (show 0 ≤ W + a by dsimp [W, a]; linarith)
  dsimp [W, a] at size ⊢
  linarith [sq_nonneg s]

open WastedSpace.CompressionAngles WastedSpace.NonintegerOptima

/-- At a side with the indicated fractional part and waste, the mean
comparison produces a packing with the prescribed number of tiles. -/
theorem replacement {m n : ℕ} {L x : ℝ} (eq : L = m + x) (hL : 10 ^ 6 ≤ L)
    (hx : 1 / 33 < x) (hx' : x < 1) (hN : L / 20 < L ^ 2 - n) :
    side 2 n ≤ L - 1 / 2000 := by
  obtain ⟨c, s, hc, hs, ht, unit, height, many⟩ := comparison hL hx hx' hN
  have big : 7999 ≤ m := by exact_mod_cast (show 7999 ≤ (m : ℝ) by linarith)
  have ca : ((m - 7999 : ℕ) : ℝ) = L - x - 7999 := by
    rw [Nat.cast_sub big]
    push_cast
    linarith
  have cp : c ≤ 1 := by nlinarith [sq_nonneg s]
  apply Goebel.fit_side (β := Real.arccos c) (by linarith)
  apply (Goebel.Bands.square (q := 8000) (a := m - 7999) (L := L - 1 / 2000)
    hc hs unit (by rw [ca]; norm_num; linarith) (by rw [ca]; norm_num; linarith)).lower
  push_cast
  exact many.le.trans (le_of_eq (by linear_combination -s * height))

/-- Near a large grid the two-band construction beats the fractional-part
threshold, regardless of the lower bound for upright squares and diamonds. -/
theorem near_grid {m j : ℕ} (hm : 10 ^ 6 ≤ m) (hj : 1 ≤ j) (few : 100 * j ≤ m) :
    (m : ℝ) < minimumSide (m ^ 2 + j) ∧ side 2 (m ^ 2 + j) < m + 1 / 33 := by
  have large : (10 : ℝ) ^ 6 ≤ m := by exact_mod_cast hm
  constructor
  · have area := minimum_area (m ^ 2 + j)
    push_cast at area
    nlinarith [show (1 : ℝ) ≤ j by exact_mod_cast hj, (minimumSide_attained (m ^ 2 + j)).1]
  apply (Goebel.above_grid (show 0 < m by omega) j).trans_lt
  have cost : (j : ℝ) / (2 * m) ≤ 1 / 200 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show 100 * (j : ℝ) ≤ m by exact_mod_cast few]
  have root : 125 ≤ (2 * (m : ℝ)) ^ (1 / 3 : ℝ) := by
    calc
      125 = ((125 : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 125)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have tilt : (3 : ℝ) / (2 * (m : ℝ)) ^ (1 / 3 : ℝ) ≤ 3 / 125 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) root
  linarith

end SquarePacking.Diamonds
