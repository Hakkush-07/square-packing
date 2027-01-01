module

public import SquarePacking.Deficiency.Rectangle.WeightedPrice
public import SquarePacking.Deficiency.Rectangle.UniformBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clipping, signed gain and the common cut

Keep the relative part of the travel error paired with the local tilt.
This replaces the square-root loss in the number of columns by the first
moment of the inclinations. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

open Ordered

namespace Wide

variable {n : ℕ} {c : ℕ → Arc} {r : ℕ → ℝ} {A d v q t p : ℝ}

/-- All dimensional errors are measured in units v = 1/X. -/
structure Arcs (c : ℕ → Arc) (n : ℕ) (r : ℕ → ℝ) (A d v q : ℝ) : Prop where
  nd : 0 ≤ d
  sd : d ≤ 1
  pv : 0 < v
  na : 0 ≤ A
  nq : 0 ≤ q
  small : A * v ≤ d
  tilt : ∀ i < n, |(c (i + 1)).tilt| ≤ A * v
  nn : ∀ i < n, 0 ≤ r i
  sum : (∑ i ∈ Finset.range n, r i) ≤ d
  travel : ∀ i < n, |(c (i + 1)).travel - (c (i + 1)).tilt| ≤
    r i + d * |(c (i + 1)).tilt|
  squares : energy c n ≤ q * v
  tiny : q * v ≤ d

def factor (A q p : ℝ) := 2 + (3 * A + q + 5) / p

namespace Arcs

variable (g : Arcs c n r A d v q)
include g

theorem gain_bound (nt : 0 ≤ t)
    (cost : t * (∑ i ∈ Finset.range n, |(c (i + 1)).tilt|) ≤ d * v) :
    energy c n - totalGain c t n ≤ (A + q + 1) * d * v := by
  have point (i) (hi : i ∈ Finset.range n) :
      (c (i + 1)).tilt ^ 2 - gain c t i ≤ A * v * r i +
        d * (c (i + 1)).tilt ^ 2 + t * |(c (i + 1)).tilt| := by
    have lt := Finset.mem_range.mp hi
    have b := column_error (c (i + 1)) nt le_rfl
    unfold gain
    have h := mul_le_mul_of_nonneg_left (g.travel i lt) (abs_nonneg (c (i + 1)).tilt)
    rw [mul_add, mul_left_comm _ d, ← sq, sq_abs] at h
    linarith only [(abs_le.mp b).1, h, mul_le_mul_of_nonneg_right (g.tilt i lt) (g.nn i lt)]
  have b := Finset.sum_le_sum point
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at b
  have s := g.squares
  rw [energy, Nat.Ico_zero_eq_range] at s
  rw [energy, totalGain, Nat.Ico_zero_eq_range]
  linarith only [b, cost, mul_le_mul_of_nonneg_left g.sum (mul_nonneg g.na g.pv.le),
    mul_le_mul_of_nonneg_left s g.nd]

theorem individual {i : ℕ} (hi : i < n) : r i ≤ d :=
  (Finset.single_le_sum (fun j hj => g.nn j (Finset.mem_range.mp hj))
    (Finset.mem_range.mpr hi)).trans g.sum

theorem length {i : ℕ} (hi : i < n) :
    |(c (i + 1)).travel| ≤ r i + 2 * |(c (i + 1)).tilt| := by
  linarith only [g.travel i hi, abs_sub_abs_le_abs_sub (c (i + 1)).travel (c (i + 1)).tilt,
    mul_le_mul_of_nonneg_right g.sd (abs_nonneg (c (i + 1)).tilt)]

theorem split (zero : (c 0).tilt = 0) (last : (c (n + 1)).tilt = 0)
    (pp : 0 < p) (peak : ∃ i < n, p * v ≤ |(c (i + 1)).coeff t|)
    (price : (1 - d) * totalPrice c t n ≤ energy c n + (2 * A + 4) * d * v)
    (gain : energy c n - totalGain c t n ≤ (A + q + 1) * d * v) :
    ∃ j ≤ n, unitPeriod.real (missed c (Finset.Ico 0 j)) ≤ (2 * factor A q p + 3) * d ∧
      unitPeriod.real (missed c (Finset.Ico j n)) ≤ (2 * factor A q p + 3) * d := by
  obtain ⟨i, hi, hp⟩ := peak
  have large := (mul_le_mul_of_nonneg_left hp zero_le_two).trans (peak_price t zero last hi)
  have pos := (mul_pos zero_lt_two (mul_pos pp g.pv)).trans_le large
  have nd := g.nd
  have na := g.na
  have nq := g.nq
  let a := 3 * A + q + 5
  have pa : 0 < a := by unfold a; positivity
  have sep : 2 * (totalPrice c t n - totalGain c t n) ≤ factor A q p * d * totalPrice c t n := by
    have b := mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ (a / p) * d)
    rw [show a / p * d * (2 * (p * v)) = 2 * a * d * v by field_simp] at b
    unfold factor
    unfold a at b
    linarith only [price, gain, b]
  have len (j) (hj : j < n) : |(c (j + 1)).travel| ≤ 3 * d := by
    linarith only [g.length hj, g.individual hj, g.tilt j hj, g.small]
  obtain ⟨j, hj, l, u⟩ := common_split zero last pos (by unfold factor; positivity)
    sep (by positivity) len
  exact ⟨j, hj, by linarith only [l, nd], by linarith only [u]⟩

end Arcs

end Wide

end SquarePacking.Deficiency.Rectangle
