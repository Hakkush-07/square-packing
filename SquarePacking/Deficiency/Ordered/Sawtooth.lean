module

public import SquarePacking.Deficiency.Ordered.Price
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sawtooth cuts on the circle

The interface price is the least upper bound of twice the difference
of the weighted sawteeth. A supremum is needed at the open end of each
branch. At coincident phases only one branch is present.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Deficiency.Ordered

def saw (z v : ℝ) := Int.fract (v - z) - 1 / 2

def separation (z y : ℝ) := min (Int.fract (y - z)) (1 - Int.fract (y - z))

theorem separation_le_one (z y : ℝ) : separation z y ≤ 1 :=
  (min_le_left _ _).trans (Int.fract_lt_one _).le

theorem change_cut (z y v : ℝ) : |saw z v - saw y v| ≤ 1 - separation z y := by
  unfold saw separation
  rcases Int.fract_add_eq_or (y - z) (v - y) with h | h <;>
    rw [show y - z + (v - y) = v - z by ring] at h
  · rw [h, show Int.fract (y - z) + Int.fract (v - y) - 1 / 2 -
      (Int.fract (v - y) - 1 / 2) = Int.fract (y - z) by ring,
      abs_of_nonneg (Int.fract_nonneg _)]
    linarith only [min_le_right (Int.fract (y - z)) (1 - Int.fract (y - z))]
  · rw [abs_of_nonpos (by linarith [Int.fract_lt_one (y - z)])]
    linarith only [h, min_le_left (Int.fract (y - z)) (1 - Int.fract (y - z))]

private theorem branch_bound {a b d : ℝ} (h : |b| ≤ d) :
    a * b ≤ d * |a| := by
  apply (le_abs_self (a * b)).trans
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg a)

/-- A single cut can use at most half of the interface price. -/
theorem saw_le_price (w v A B z : ℝ) :
    2 * (A * saw z w - B * saw z v) ≤ price (Int.fract (w - v)) A B := by
  let p := Int.fract (w - v)
  have hp : 0 ≤ p := Int.fract_nonneg _
  have hlo := Int.fract_nonneg (v - z)
  have hhi := Int.fract_lt_one (v - z)
  have h := Int.fract_add_eq_or (w - v) (v - z)
  rw [show w - v + (v - z) = w - z by ring] at h
  change Int.fract (w - z) = p + _ ∨ Int.fract (w - z) = p + _ - 1 at h
  unfold saw
  rcases h with h | h
  · have b := branch_bound (a := A - B)
      (show |2 * Int.fract (v - z) - (1 - p)| ≤ 1 - p from
        abs_le.mpr ⟨by linarith, by linarith [Int.fract_lt_one (w - z)]⟩)
    have s : 2 * (A * (Int.fract (w - z) - 1 / 2) - B * (Int.fract (v - z) - 1 / 2)) ≤
        (1 - p) * |A - B| + p * (A + B) := by rw [h]; linarith only [b]
    apply s.trans
    change _ ≤ price p A B
    rw [price]
    split
    · rename_i eq
      simp [eq]
    · exact le_max_left ..
  · have pos : p ≠ 0 := by linarith [Int.fract_nonneg (w - z)]
    have b := branch_bound (a := A - B)
      (show |2 * Int.fract (v - z) - (2 - p)| ≤ p from
        abs_le.mpr ⟨by linarith [Int.fract_nonneg (w - z)], by linarith⟩)
    change _ ≤ price p A B
    rw [price, ite_eq_right pos, h]
    exact le_max_of_le_right (by linarith only [b])

private theorem branch_least {r a b m : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Ico (-r) r, a * t + b ≤ m) : r * |a| + b ≤ m := by
  have sub : Icc (-r) r ⊆ {t : ℝ | a * t + b ≤ m} := by
    rw [← closure_Ico (show -r ≠ r by linarith)]
    exact closure_minimal (fun t ht => h t ht)
      (isClosed_le ((continuous_const.mul continuous_id').add continuous_const) continuous_const)
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, mul_comm]
    exact sub (right_mem_Icc.mpr (by linarith))
  · have left : a * -r + b ≤ m := sub (left_mem_Icc.mpr (by linarith))
    rw [abs_of_nonpos ha]
    linarith

/-- Exact optimization over all real representatives of the cut. -/
theorem price_isLUB (w v A B : ℝ) :
    IsLUB (range (fun z => 2 * (A * saw z w - B * saw z v)))
      (price (Int.fract (w - v)) A B) := by
  refine ⟨forall_mem_range.mpr (saw_le_price w v A B), ?_⟩
  intro m hm
  let p := Int.fract (w - v)
  have hp : 0 ≤ p := Int.fract_nonneg _
  have sp : p < 1 := Int.fract_lt_one _
  have val (x : ℝ) (hx : x ∈ Ico 0 1) :
      2 * (A * (Int.fract (p + x) - 1 / 2) - B * (x - 1 / 2)) ≤ m := by
    have h : 2 * (A * saw (v - x) w - B * saw (v - x) v) ≤ m :=
      hm (mem_range_self (v - x))
    rw [saw, saw, show w - (v - x) = w - v + x by ring, ← Int.fract_fract_add,
      sub_sub_cancel, Int.fract_eq_self.mpr hx] at h
    exact h
  have first : (1 - p) * |A - B| + p * (A + B) ≤ m := by
    apply branch_least (by linarith)
    intro t ht
    obtain ⟨lo, hi⟩ := ht
    let x := (t + 1 - p) / 2
    have s := val x ⟨by unfold x; linarith, by unfold x; linarith⟩
    rw [Int.fract_eq_self.mpr (show p + x ∈ Ico 0 1 from
      ⟨by unfold x; linarith, by unfold x; linarith⟩)] at s
    unfold x at s
    linarith only [s]
  change price p A B ≤ m
  rw [price]
  split
  · rename_i eq
    simpa [eq] using first
  · rename_i ne
    refine max_le first (sub_le_iff_le_add.mpr ?_)
    have aux : p * |A - B| + (-(1 - p) * (A + B)) ≤ m := by
      apply branch_least (lt_of_le_of_ne hp (Ne.symm ne))
      intro t ht
      obtain ⟨lo, hi⟩ := ht
      let x := (t + 2 - p) / 2
      have s := val x ⟨by unfold x; linarith, by unfold x; linarith⟩
      rw [← Int.fract_sub_one, Int.fract_eq_self.mpr (show p + x - 1 ∈ Ico 0 1 from
        ⟨by unfold x; linarith, by unfold x; linarith⟩)] at s
      unfold x at s
      linarith only [s]
    linarith only [aux]

end SquarePacking.Deficiency.Ordered
