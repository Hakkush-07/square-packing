module

public import SquarePacking.SquareCovering.Construction.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The sheared triangular array at the bottom of a pair -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Construction

namespace Scale

variable (s : Scale)

/-- Small shift between neighboring tiles in each tilted row. -/
def d := s.z / (s.g ^ 2 + s.z * s.q)

theorem denom : 0 < s.g ^ 2 + s.z * s.q :=
  add_pos (sq_pos_of_pos s.hg) (mul_pos s.hz s.hq)

theorem hd : 0 < s.d := div_pos s.hz s.denom

def row (i j : ℕ) := block s.q s.g (j + i * s.q) (i + s.d * j) 1 1

def array : Region := fun x y => ∃ i < s.N, ∃ j < s.N - i, s.row i j x y

theorem array_cost : Build s.angles (s.N * (s.N + 1 : ℝ) / 2) s.array := by
  let U (i : ℕ) : Region := fun x y => ∃ j < s.N - i, s.row i j x y
  have rows (i : ℕ) (hi : i < s.N) : Build s.angles (s.N + -1 * (i : ℝ)) (U i) := by
    have tiles (j : ℕ) (_ : j < s.N - i) : Build s.angles (1 + 0 * (j : ℝ)) (s.row i j) := by
      simpa [row] using Build.rotated s.up s.hg s.g_sq (j + i * s.q) (i + s.d * j)
        (by decide : 0 < 1) (by decide : 0 < 1)
    simpa [U, Nat.cast_sub hi.le, sub_eq_add_neg] using Build.layers (s.N - i) 1 0 (s.row i) tiles
  exact (Build.layers s.N s.N (-1) U rows).mono (le_of_eq (by ring)) (fun _ _ h => h)

/-- At fixed horizontal frame coordinate, take the first row whose top
reaches the point. Its bottom is no higher than the preceding top,
since the column index is nonincreasing. -/
private theorem select_row {u v : ℝ} (hu : 0 ≤ u) (left : s.q * v ≤ u)
    (bottom : s.d * u ≤ v) {i : ℕ} (hi : i < s.N)
    (right : u < s.N - i + i * s.q)
    (top : v ≤ i + 1 + s.d * (⌊u - i * s.q⌋₊ : ℝ)) :
    ∃ k < s.N, ∃ j < s.N - k, u ∈ Icc (j + k * s.q) (j + k * s.q + 1) ∧
      v ∈ Icc (k + s.d * j) (k + s.d * j + 1) := by
  let P (k : ℕ) := v ≤ k + 1 + s.d * (⌊u - k * s.q⌋₊ : ℝ)
  have ex : ∃ k, P k := ⟨i, top⟩
  let k := Nat.find ex
  let j := ⌊u - k * s.q⌋₊
  have hk : k ≤ i := Nat.find_min' ex top
  have ht : v ≤ k + 1 + s.d * j := Nat.find_spec ex
  have low : k + s.d * j ≤ v := by
    by_cases zero : k = 0
    · simpa [j, zero] using (mul_le_mul_of_nonneg_left (Nat.floor_le hu) s.hd.le).trans bottom
    have prev : ¬P (k - 1) := Nat.find_min ex (show k - 1 < k by omega)
    have le : (k : ℝ) = ↑(k - 1) + (1 : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    have sub : j ≤ ⌊u - (k - 1 : ℕ) * s.q⌋₊ := by
      apply Nat.floor_mono
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le k 1)) s.hq.le) _
    unfold P at prev
    linarith only [not_le.mp prev, le,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sub) s.hd.le]
  have ku : k * s.q ≤ u := by
    have kv : (k : ℝ) ≤ v := le_trans (le_add_of_nonneg_right
      (mul_nonneg s.hd.le (Nat.cast_nonneg j))) low
    linarith only [mul_le_mul_of_nonneg_left kv s.hq.le, left]
  have ju : (j : ℝ) ≤ u - k * s.q := Nat.floor_le (sub_nonneg.mpr ku)
  have ik : (k : ℝ) ≤ i := by exact_mod_cast hk
  have jn : j < s.N - k := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_sub (hk.trans hi.le)]
    linarith only [right, ju, mul_le_mul_of_nonneg_right ik
      (show 0 ≤ 1 - s.q by linarith [s.qp, s.p_small])]
  exact ⟨k, hk.trans_lt hi, j, jn, ⟨by linarith only [ju],
    by linarith only [show u - k * s.q < j + 1 from Nat.lt_floor_add_one _]⟩,
    low, by linarith only [ht]⟩

/-- Convert the sloping cut to frame coordinates without rounding either boundary. -/
theorem array_hit {x y : ℝ} {i : ℕ} (hi : i < s.N) (hx : 0 ≤ x)
    (bottom : s.p * x ≤ y) (cut : y - s.p * x ≤ (i + 1 : ℝ) * s.g - s.z)
    (right : x + s.q * y < s.g * (s.N - i + i * s.q)) : s.array x y := by
  let u := (x + s.q * y) / s.g
  let v := (y - s.q * x) / s.g
  have hu : s.g * u = x + s.q * y := mul_div_cancel₀ _ s.hg.ne'
  have hv : s.g * v = y - s.q * x := mul_div_cancel₀ _ s.hg.ne'
  have back : s.g * x = u - s.q * v := by
    apply mul_left_cancel₀ s.hg.ne'
    linear_combination x * s.g_sq - hu + s.q * hv
  have shear : (s.g ^ 2 + s.z * s.q) * v - s.z * u = s.g * (y - s.p * x) := by
    unfold p
    linear_combination s.g * hv + s.z * back
  have pos : 0 ≤ u := div_nonneg
    (add_nonneg hx (mul_nonneg s.hq.le ((mul_nonneg s.hp.le hx).trans bottom))) s.hg.le
  have left : s.q * v ≤ u := by linarith only [back, mul_nonneg s.hg.le hx]
  have base : s.d * u ≤ v := by
    rw [d, div_mul_eq_mul_div, div_le_iff₀ s.denom]
    linarith only [shear, mul_nonneg s.hg.le (sub_nonneg.mpr bottom)]
  have bound : u < s.N - i + i * s.q := by
    apply lt_of_mul_lt_mul_left _ s.hg.le
    rwa [hu]
  have top : v ≤ i + 1 + s.d * (⌊u - i * s.q⌋₊ : ℝ) := by
    let j := ⌊u - i * s.q⌋₊
    have eq : (s.g ^ 2 + s.z * s.q) * s.d = s.z := mul_div_cancel₀ _ s.denom.ne'
    have f : u - i * s.q < j + 1 := Nat.lt_floor_add_one _
    apply le_of_mul_le_mul_left _ s.denom
    rw [mul_add, ← mul_assoc _ s.d, eq]
    have g1 : 1 ≤ s.g := by unfold g; linarith [s.hz]
    linarith only [shear, mul_le_mul_of_nonneg_left cut s.hg.le,
      mul_lt_mul_of_pos_left f s.hz, mul_pos s.hz s.hq,
      mul_le_mul_of_nonneg_left g1 s.hz.le]
  exact s.select_row pos left base hi bound top

end Scale

end SquarePacking.SquareCovering.Construction
