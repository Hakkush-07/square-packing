module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Two tilted bands for global improvements of Göbel packings

The finite certificates use rational coordinates. For large sides the proof
averages stack counts over a translation. Here we prove the stack criterion,
solve the height equation and compare the resulting mean with the required
excess. Goebel.Average proves the common shift estimate and
Goebel.Assembly places the tiles and combines the two bands.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

open Real

/-- A stack of height i with first coordinate in [z,z + 1] has room in the
second coordinate exactly on the stated interval, subject to two size tests. -/
theorem stack_interval {W H c s z i : ℝ} (hc : 0 < c) (hs : 0 < s)
    (unit : c ^ 2 + s ^ 2 = 1) :
    max ((c * (z + 1) - W) / s) (-s * z / c) + i ≤
        min (c * z / s) ((H - s * (z + 1)) / c) ↔
      c + i * s ≤ W ∧ i * c * s ≤ z ∧ z ≤ c * W + s * H - 1 - i * c * s ∧ s + i * c ≤ H := by
  rw [← max_add_add_right, max_le_iff, le_min_iff, le_min_iff]
  have scale {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
      a / u + i ≤ b / v ↔ a * v + i * v * u ≤ b * u := by
    rw [le_div_iff₀ hv, add_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le,
      div_le_iff₀ hu]
    constructor <;> intro <;> linarith
  have same {u : ℝ} (hu : 0 < u) (a b : ℝ) :
      a / u + i ≤ b / u ↔ a + i * u ≤ b := by
    rw [le_div_iff₀ hu, add_mul, div_mul_cancel₀ _ hu.ne']
  rw [same hs, same hc, scale hs hc, scale hc hs]
  have hz := congrArg (fun t : ℝ => t * z) unit
  constructor
  · rintro ⟨⟨_, _⟩, _, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨_, _, _, _⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Use the positive cosine branch. The squared equation is continuous
even at an endpoint and avoids a numerical approximation to the root. -/
theorem tilt {n H t : ℝ} (hn : 0 < n) (ht : 0 < t) (hHt : t < H)
    (hH : H < n) (endTest : n ^ 2 * (1 - t ^ 2) < (H - t) ^ 2) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ s < t ∧ c ^ 2 + s ^ 2 = 1 ∧ n * c + s = H := by
  let f (s : ℝ) := n ^ 2 * (1 - s ^ 2) - (H - s) ^ 2
  have lo : 0 < f 0 := by
    unfold f
    nlinarith [mul_pos (sub_pos.mpr hH) (show 0 < n + H by linarith)]
  have hi : f t < 0 := sub_neg.mpr endTest
  obtain ⟨s, ⟨hs, hs'⟩, eq⟩ := intermediate_value_Icc' ht.le
    (show ContinuousOn f _ by unfold f; fun_prop) (Set.mem_Icc.mpr ⟨hi.le, lo.le⟩)
  refine ⟨(H - s) / n, s, div_pos (by linarith) hn,
    lt_of_le_of_ne hs (by rintro rfl; exact lo.ne eq.symm),
    lt_of_le_of_ne hs' (by rintro rfl; exact hi.ne eq), ?_, ?_⟩
  · unfold f at eq
    rw [div_pow, ← eq_sub_iff_add_eq, div_eq_iff (pow_ne_zero 2 hn.ne')]
    linarith
  · rw [mul_div_cancel₀ _ hn.ne']
    ring

/-- Mean excess above the m by m grid at side m + y with stacks up to height 15. -/
def excess (m y c s : ℝ) : ℝ :=
  2 * (y - s) * m + 14 * s + y * (y - s) - 30 * (1 + s * c - s ^ 2)

theorem band_sum {m y c s : ℝ} (height : 15 * c + s = 14 + y) :
    (m - 14) ^ 2 + (15 * c * (m + y) - 15 * (1 + s * c - s ^ 2)) +
      (15 * c * (m - 14) - 15 * (1 + s * c - s ^ 2)) = m ^ 2 + excess m y c s := by
  unfold excess
  linear_combination (2 * m + y - 14) * height

/-- Every target in the staircase and longer-strip range admits a strictly
smaller fractional part with a mean exceeding the target. -/
theorem improve {m x d : ℝ} (hm : 100 ≤ m) (hx : 1 / 2 < x) (hx' : x < 1)
    (hd : d < (2 * x - 1) * m + 1 / 2) :
    ∃ y c s : ℝ, 1 / 2 < y ∧ y < x ∧ 0 < c ∧ 0 < s ∧ s < 1 / 3 ∧
      c ^ 2 + s ^ 2 = 1 ∧ 15 * c + s = 14 + y ∧ d < excess m y c s := by
  have mp : 0 < m := by linarith
  let δ := min ((x - 1 / 2) / 2) (1 / (4 * m))
  have pos : 0 < δ := lt_min (by linarith) (by positivity)
  have small : δ ≤ (x - 1 / 2) / 2 := min_le_left _ _
  have cost : δ * (4 * m) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4 * m)).mp (min_le_right _ _)
  let y := x - δ
  have low : 1 / 2 < y := by unfold y; linarith
  have high : y < x := by unfold y; linarith
  obtain ⟨c, s, hc, hs, ht, unit, eq⟩ := tilt (n := 15) (t := 1 / 3) (H := 14 + y)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by nlinarith)
  refine ⟨y, c, s, low, high, hc, hs, ht, unit, eq, ?_⟩
  have loss : s * c - s ^ 2 ≤ 2 / 9 := by
    nlinarith [mul_nonneg hs.le (show 0 ≤ 1 - c by linarith),
      mul_nonneg (show 0 ≤ 1 / 3 - s by linarith) (show 0 ≤ 2 / 3 - s by linarith)]
  have gain := mul_nonneg (show 0 ≤ 1 / 3 - s by linarith) (show 0 ≤ 2 * m - 14 by linarith)
  have extra := mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ y - s by linarith)
  unfold excess
  dsimp [y] at extra ⊢
  linarith

/-- For standard strips it suffices to beat the target minus one, since the
realised count is integral. The fractional part 13 / 20 works throughout. -/
theorem standard {m : ℝ} (hm : 100 ≤ m) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ s < 289 / 1000 ∧ c ^ 2 + s ^ 2 = 1 ∧
      15 * c + s = 14 + 13 / 20 ∧ (√2 - 1) * m + 2 - 2 * √2 < excess m (13 / 20) c s := by
  obtain ⟨c, s, hc, hs, ht, unit, eq⟩ := tilt (n := 15) (t := 289 / 1000) (H := 14 + 13 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c, s, hc, hs, ht, unit, eq, ?_⟩
  have loss : 1 + s * c - s ^ 2 < 1194 / 1000 := by
    nlinarith [congrArg (fun t : ℝ => t * s) eq,
      mul_nonneg (show 0 ≤ 289 / 1000 - s by linarith)
        (show 0 ≤ 293 / 20 - 16 * (289 / 1000 + s) by linarith)]
  have root : √2 ≤ 14143 / 10000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have gain := mul_nonneg (show 0 ≤ 289 / 1000 - s by linarith)
    (show 0 ≤ 2 * m - 14 + 13 / 20 by linarith)
  have bound := mul_le_mul_of_nonneg_right root (show 0 ≤ m - 2 by linarith)
  unfold excess
  linarith

end SquarePacking.Goebel.Bands
