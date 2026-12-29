module

public import SquarePacking.Deficiency.Ordered.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two missed cuts

Columns are numbered from 1 to n, with zero tilts at 0 and n + 1.
Index i refers to the gap after column i and the travel of column i + 1.
Thus a split after j uses the half-open index ranges [0,j) and [j,n).
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Ordered

def Arc.coeff (a : Arc) (t : ℝ) := clip t a.tilt

variable (a : ℕ → Arc) (t : ℝ)

def missed (s : Finset ℕ) := {z : ℝ | ∀ i ∈ s, z ∉ (a (i + 1)).cuts}

def gap (i : ℕ) := price (Int.fract ((a i).finish - (a (i + 1)).start))
  ((a i).coeff t) ((a (i + 1)).coeff t)

def gain (i : ℕ) := (a (i + 1)).coeff t * (a (i + 1)).travel

def totalPrice (n : ℕ) := ∑ i ∈ Finset.Ico 0 (n + 1), gap a t i

def totalGain (n : ℕ) := ∑ i ∈ Finset.Ico 0 n, gain a t i

private theorem variation {l r : ℕ} (hlr : l ≤ r) :
    abs (|(a r).coeff t| - |(a l).coeff t|) ≤ ∑ i ∈ Finset.Ico l r, gap a t i := by
  rw [← Finset.sum_Ico_sub (fun i => |(a i).coeff t|) hlr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_sub_comm]
  exact magnitude_le_price (Int.fract_nonneg _) (Int.fract_lt_one _) _ _

variable {a t} {n j : ℕ}

/-- Go from zero to any column and back. No maximizing index is needed. -/
theorem peak_price (t : ℝ) (h₀ : (a 0).tilt = 0) (h₁ : (a (n + 1)).tilt = 0)
    (hj : j ≤ n) : 2 * |(a j).coeff t| ≤ totalPrice a t n := by
  have e := add_le_add (variation a t (Nat.zero_le j))
    (variation a t (hj.trans (Nat.le_succ n)))
  rw [Finset.sum_Ico_consecutive _ (Nat.zero_le j) (hj.trans (Nat.le_succ n))] at e
  simpa [Arc.coeff, h₀, h₁, two_mul, totalPrice] using e

private def potential (a : ℕ → Arc) (t z : ℝ) (i : ℕ) :=
  2 * ((a i).coeff t * saw z (a i).finish)

private theorem one_cut (t : ℝ) {l r : ℕ} {z : ℝ} (hlr : l ≤ r)
    (hz : z ∈ missed a (Finset.Ico l r)) :
    2 * (∑ i ∈ Finset.Ico l r, gain a t i) ≤
      (∑ i ∈ Finset.Ico l r, gap a t i) + (potential a t z r - potential a t z l) := by
  rw [← Finset.sum_Ico_sub (potential a t z) hlr, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [gain, ← (a (i + 1)).saw_travel (hz i hi)]
  unfold potential gap
  linarith only [saw_le_price (a i).finish (a (i + 1)).start
    ((a i).coeff t) ((a (i + 1)).coeff t) z]

private theorem switch (a : ℕ → Arc) (t z y : ℝ) (j : ℕ) :
    potential a t z j - potential a t y j ≤ 2 * |(a j).coeff t| * (1 - separation z y) := by
  unfold potential
  rw [← mul_sub, ← mul_sub, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (change_cut z y _) (abs_nonneg _)

variable {z y : ℝ}

/-- The only charge for changing the cut is at column j. -/
theorem two_cuts (t : ℝ) (h₀ : (a 0).tilt = 0) (h₁ : (a (n + 1)).tilt = 0)
    (hj : j ≤ n) (hz : z ∈ missed a (Finset.Ico 0 j)) (hy : y ∈ missed a (Finset.Ico j n)) :
    2 * totalGain a t n ≤ totalPrice a t n + 2 * |(a j).coeff t| * (1 - separation z y) := by
  have left : potential a t z 0 = 0 := by simp [potential, Arc.coeff, h₀]
  have right : potential a t y n ≤ gap a t n := by
    simpa [potential, gap, Arc.coeff, h₁] using saw_le_price (a n).finish (a (n + 1)).start
      ((a n).coeff t) ((a (n + 1)).coeff t) y
  rw [totalGain, totalPrice, Finset.sum_Ico_succ_top (Nat.zero_le n),
    ← Finset.sum_Ico_consecutive (gap a t) (Nat.zero_le j) hj,
    ← Finset.sum_Ico_consecutive (gain a t) (Nat.zero_le j) hj]
  linarith only [one_cut t (Nat.zero_le j) hz, one_cut t hj hy, left, right, switch a t z y j]

/-- Express separation using just the total price and the gain. -/
theorem separation_bound (t : ℝ) (h₀ : (a 0).tilt = 0) (h₁ : (a (n + 1)).tilt = 0)
    (hj : j ≤ n) (hz : z ∈ missed a (Finset.Ico 0 j)) (hy : y ∈ missed a (Finset.Ico j n)) :
    separation z y * totalPrice a t n ≤ 2 * (totalPrice a t n - totalGain a t n) := by
  have h := mul_le_mul_of_nonneg_right (peak_price t h₀ h₁ hj)
    (sub_nonneg.mpr (separation_le_one z y))
  linarith only [two_cuts t h₀ h₁ hj hz hy, h]

end SquarePacking.Deficiency.Ordered
