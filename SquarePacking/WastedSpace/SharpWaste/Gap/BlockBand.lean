module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClockBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A full period of grid origins inside a principal band -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- All nodes, including both ends of every block, stay in the band.
At most two block lengths are lost before any failed tests are removed. -/
theorem block_band {N : ℕ} {l u d : ℝ} (pn : 0 < N) (nd : d ≠ 0)
    (room : |N * d| ≤ u - l) :
    let q := N * d
    ∃ (a : ℝ) (n : ℕ), u - l - 2 * |q| ≤ n * |q| ∧ n * |q| ≤ u - l ∧
      ∀ z ∈ Ioc a (a + |q|), ∀ i ∈ Finset.range n, ∀ j : ℕ, j ≤ N →
        z + i * q + j * d ∈ Icc l u := by
  intro q
  have pq : 0 < |q| := abs_pos.mpr (mul_ne_zero (by positivity) nd)
  let n := ⌊(u - l) / |q|⌋₊ - 1
  have one : 1 ≤ (u - l) / |q| := (one_le_div pq).mpr room
  have eq : (n : ℝ) + 1 = ⌊(u - l) / |q|⌋₊ := by
    exact_mod_cast Nat.sub_add_cancel (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (u - l) / |q| by simpa))
  have top : ((n : ℝ) + 1) * |q| ≤ u - l := by
    rw [eq]
    exact (le_div_iff₀ pq).mp (Nat.floor_le (by linarith))
  have low : u - l < ((n : ℝ) + 1 + 1) * |q| := by
    rw [eq]
    exact (div_lt_iff₀ pq).mp (Nat.lt_floor_add_one _)
  refine ⟨if 0 < d then l else u - |q|,n,by linarith,by linarith,?_⟩
  intro z hz i hi j hj
  have in' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
  have jn : (j : ℝ) ≤ N := by exact_mod_cast hj
  have fit := (mul_le_mul_of_nonneg_right (add_le_add_left in' 1) pq.le).trans top
  rcases nd.lt_or_gt with hd|hd
  · have neg : q < 0 := mul_neg_of_pos_of_neg (by positivity) hd
    rw [ite_eq_right hd.not_gt,abs_of_neg neg] at hz
    rw [abs_of_neg neg] at fit
    have left : q ≤ j * d := mul_le_mul_of_nonpos_right jn hd.le
    constructor
    · linarith [hz.1]
    linarith [hz.2,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg i) neg.le,
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) hd.le]
  have pos : 0 < q := mul_pos (by positivity) hd
  rw [ite_eq_left hd,abs_of_pos pos] at hz
  rw [abs_of_pos pos] at fit
  have right : j * d ≤ q := mul_le_mul_of_nonneg_right jn hd.le
  constructor
  · linarith [hz.1,mul_nonneg (Nat.cast_nonneg i) pos.le,mul_nonneg (Nat.cast_nonneg j) hd.le]
  linarith [hz.2]

end SquarePacking.WastedSpace.SharpWaste.Gap
