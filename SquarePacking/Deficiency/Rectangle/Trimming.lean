module

public import SquarePacking.Deficiency.Rectangle.Tilts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted cost of all the interfaces

Regroup the two incident faces by physical column before summing. The
term containing a peak is paid by the mixed moment. Only the residual
term is multiplied by a uniform upper bound on the inclination mass. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

namespace Columns

variable {m n a h : ℕ} {Q : Packing (Fin m) n n} {D : Band Q}
  {K s T Z ζ Y : ℝ} {R : D.Room a h (h + h) Y ζ}

def trimming (L : Layout n (h + h)) (ph : 0 < h) :=
  (L.scan (tent h ph) (tent_height h ph)).trimming

private theorem regroup (L : Layout n (h + h)) (ph : 0 < h) :
    trimming L ph = (1 / (h : ℝ)) * ∑ j ∈ Finset.range n,
      4 * ((L.F.step j).trim + (L.F.step (j + 1)).trim) * (L.stack (j + 1)).slopes (h + h) := by
  let b := fun i => (L.F.step i).trim
  let v := fun i => (L.stack i).slopes (h + h)
  have left : v 0 = 0 := by
    apply Finset.sum_eq_zero
    exact fun j hj => abs_eq_zero.mpr (L.left j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2
  have right : v (n + 1) = 0 := by
    apply Finset.sum_eq_zero
    exact fun j hj => abs_eq_zero.mpr (L.right j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2
  change (∑ i ∈ Finset.range (n + 1), 1 / (h : ℝ) * (4 * b i * (v i + v (i + 1)))) =
    1 / (h : ℝ) * ∑ j ∈ Finset.range n, 4 * (b j + b (j + 1)) * v (j + 1)
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun i => 4 * b i * v i),
    Finset.sum_range_succ (fun i => 4 * b i * v (i + 1)), left, right, mul_zero, mul_zero,
    add_zero, add_zero, add_comm]

/-- A bound on the very trimming term used by the scan price inequality. -/
theorem Control.trimming_bound (c : Control D K h s T Z) (S : Selection R) (ph : 0 < h) :
    trimming S.layout ph ≤ 112 * (s / h) * (12 * (((n : ℝ) + 1) * ζ) + 84 * Z) := by
  have ns := c.nonneg
  have one (j) (hj : j ∈ Finset.range n) :
      4 * ((S.layout.F.step j).trim + (S.layout.F.step (j + 1)).trim) *
        (S.layout.stack (j + 1)).slopes (h + h) ≤
      112 * (3 * s * residual D K ζ j + 60 * s * (mass D j * D.τ j)) := by
    have lt := Finset.mem_range.mp hj
    have hit : (D.tiles j).Nonempty := ⟨_, S.mem j lt 0 (Nat.zero_le _)⟩
    have cost (i) (hi : i = j ∨ i = j + 1) :
        (S.layout.F.step i).trim ≤ 7 * (residual D K ζ j + 60 * s * D.τ j) :=
      (S.layout.F.step i).cost.trans (mul_le_mul_of_nonneg_left
        (c.incident R.positive lt hit hi) (by norm_num))
    have l := cost j (Or.inl rfl)
    have r := cost (j + 1) (Or.inr rfl)
    have lp := (S.layout.F.step j).pos
    have rp := (S.layout.F.step (j + 1)).pos
    apply (mul_le_mul_of_nonneg_left (selected_slopes S lt) (by positivity :
      0 ≤ 4 * ((S.layout.F.step j).trim + (S.layout.F.step (j + 1)).trim))).trans
    linarith only [mul_le_mul_of_nonneg_right (add_le_add l r) (mass_nn D j),
      mul_le_mul_of_nonneg_right ((mass_le D lt).trans_eq c.size) (c.residual_nn R.positive j)]
  rw [regroup]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum one)
    (by positivity : 0 ≤ 1 / (h : ℝ))).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have b := add_le_add (mul_le_mul_of_nonneg_left (c.residual_sum R.positive)
    (by positivity : 0 ≤ 3 * s)) (mul_le_mul_of_nonneg_left c.weighted (by positivity : 0 ≤ 60 * s))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b
    (by norm_num : (0 : ℝ) ≤ 112)) (by positivity : 0 ≤ 1 / (h : ℝ))).trans_eq
  ring

end Columns

end SquarePacking.Deficiency.Rectangle
