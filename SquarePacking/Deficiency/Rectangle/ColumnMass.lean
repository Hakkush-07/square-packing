module

public import SquarePacking.Deficiency.Rectangle.Strips
public import SquarePacking.Deficiency.ColumnPitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First and second moments on columns of an unbounded-width strip

Write a for the sum of the inclinations in a column. Estimating a times
the peak on each central half pays for every squared inclination, and
will also pay for the tilt-dependent part of the two interface errors. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

namespace Columns

variable {m n : ℕ} {Q : Packing (Fin m) n n} (D : Band Q) {j : ℕ}

def mass (j : ℕ) := ∑ i ∈ D.tiles j, (Q.tile i).inclination

def squares (j : ℕ) := ∑ i ∈ D.tiles j, (Q.tile i).inclination ^ 2

theorem mass_nn (j : ℕ) : 0 ≤ mass D j :=
  Finset.sum_nonneg fun i _ => (Q.tile i).inclination_nonneg

theorem mass_le (hj : j < n) : mass D j ≤ D.B :=
  le_trans (Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (abs_nonneg _)) (D.sum j hj)

theorem squares_le (hj : j < n) : squares D j ≤ mass D j * D.τ j := by
  rw [mass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_left (D.angle j hj i hi) (Q.tile i).inclination_nonneg

theorem mass_peak {H : ℝ} (ph : 4 ≤ H) (width : D.u - D.l = 8 * H)
    (col : D.col = index Q) (hj : j < n) : mass D j ≤ 27 * H * D.τ j := by
  have sub : (⋃ i ∈ D.tiles j, (Q.tile i).openTile) ⊆ zone D.l D.u j := by
    apply iUnion₂_subset
    intro i hi
    apply zone_contains
    rw [← col]
    exact hi
  have size := measureReal_mono sub (show volume (zone D.l D.u j) ≠ ∞ from
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top)
  rw [measureReal_biUnion_finset (fun _ _ _ _ h => Q.disjoint h)
    (fun i _ => (Q.tile i).isOpen_openTile.measurableSet) (fun _ _ => by simp)] at size
  have one (i) : volume.real (Q.tile i).openTile = 1 := by simp [measureReal_def]
  simp only [one, Finset.sum_const, nsmul_eq_mul, mul_one] at size
  rw [zone, buffer, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc,
    Real.volume_real_Icc, max_eq_left (by linarith), max_eq_left (by linarith)] at size
  apply (Finset.sum_le_sum fun i hi => D.angle j hj i hi).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold Band.tiles at size
  exact mul_le_mul_of_nonneg_right (by linarith only [size, ph, width]) (D.column hj).nn

private theorem weighted_point {a b f c H s : ℝ}
    (na : 0 ≤ a) (nc : 0 ≤ c) (nh : 0 ≤ H)
    (sum : a ≤ 3 * s) (peak : a ≤ 27 * H * b) (cmp : b ≤ f + c) :
    a * b ≤ 27 * H * f ^ 2 + 6 * s * c := by
  have h : a * (2 * f - b) ≤ 27 * H * f ^ 2 := by
    rcases le_total (2 * f - b) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos na h).trans (by positivity)
    exact (mul_le_mul_of_nonneg_right peak h).trans (by
      linarith only [mul_nonneg nh (sq_nonneg (b - f))])
  linarith only [h, mul_le_mul_of_nonneg_left cmp na, mul_le_mul_of_nonneg_right sum nc]

/-- The trace is used linearly for travel and quadratically for the
product of total and maximum inclination. -/
theorem trace_moments {H s A : ℝ} {f : ℝ → ℝ}
    (ph : 4 ≤ H) (width : D.u - D.l = 8 * H) (col : D.col = index Q)
    (size : D.B = 3 * s) (pa : 0 < A) (den : density Q D.l D.u ≤ s)
    (cf : Continuous f) (nf : ∀ x, 0 ≤ f x)
    (cmp : ∀ j < n, ∀ x ∈ half j, D.τ j ≤ f x + A * lineCost Q D.l D.u x) :
    D.total ≤ 2 * ((∫ x in Icc (0 : ℝ) n, f x) + A * s) ∧
    (∑ j ∈ Finset.range n, mass D j * D.τ j) ≤
      54 * H * (∫ x in Icc (0 : ℝ) n, f x ^ 2) + 12 * A * s ^ 2 := by
  have ns : 0 ≤ s := by linarith [D.nB]
  have nh : 0 ≤ H := by linarith
  obtain ⟨ic, eq⟩ := density_eq Q D.l D.u
  have nc := lineCost_nn Q D.l D.u
  constructor
  · have fi := cf.integrableOn_Icc (a := 0) (b := (n : ℝ)) (μ := volume)
    have ii : IntegrableOn (fun x => f x + A * lineCost Q D.l D.u x) (Icc (0 : ℝ) n) :=
      fi.add (ic.const_mul A)
    have nn (x) := add_nonneg (nf x) (mul_nonneg pa.le (nc x))
    have le (j) (hj : j ∈ Finset.range n) :
        D.τ j ≤ 2 * ∫ x in half j, f x + A * lineCost Q D.l D.u x := by
      have lt := Finset.mem_range.mp hj
      have h := setIntegral_mono_on (integrableOn_const (show volume (half j) ≠ ∞ from
        measure_Icc_lt_top.ne)) (ii.mono_set (half_subset lt)) measurableSet_Icc (cmp j lt)
      rw [setIntegral_const, smul_eq_mul, half_width] at h
      linarith only [h]
    apply (Finset.sum_le_sum le).trans
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    apply (half_sum ii nn).trans
    rw [integral_add fi (ic.const_mul A), integral_const_mul, eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left den pa.le)
  have fi : IntegrableOn (fun x => f x ^ 2) (Icc (0 : ℝ) n) := (cf.pow 2).integrableOn_Icc
  have ii : IntegrableOn (fun x => 27 * H * f x ^ 2 + 6 * s * A * lineCost Q D.l D.u x)
      (Icc (0 : ℝ) n) := (fi.const_mul (27 * H)).add (ic.const_mul (6 * s * A))
  have nn (x) := add_nonneg (mul_nonneg (by positivity : 0 ≤ 27 * H) (sq_nonneg (f x)))
    (mul_nonneg (by positivity : 0 ≤ 6 * s * A) (nc x))
  have le (j) (hj : j ∈ Finset.range n) :
      mass D j * D.τ j ≤ 2 * ∫ x in half j,
        27 * H * f x ^ 2 + 6 * s * A * lineCost Q D.l D.u x := by
    have lt := Finset.mem_range.mp hj
    have h := setIntegral_mono_on (integrableOn_const (show volume (half j) ≠ ∞ from
      measure_Icc_lt_top.ne)) (ii.mono_set (half_subset lt)) measurableSet_Icc
      (fun x hx => (weighted_point (mass_nn D j) (mul_nonneg pa.le (nc x))
        nh ((mass_le D lt).trans_eq size) (mass_peak D ph width col lt) (cmp j lt x hx)).trans_eq
          (by ring))
    rw [setIntegral_const, smul_eq_mul, half_width] at h
    linarith only [h]
  apply (Finset.sum_le_sum le).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (half_sum ii nn) zero_le_two).trans
  rw [integral_add (fi.const_mul (27 * H)) (ic.const_mul (6 * s * A)), integral_const_mul,
    integral_const_mul, eq]
  linarith only [mul_le_mul_of_nonneg_left den (by positivity : 0 ≤ s * A)]

end Columns

end SquarePacking.Deficiency.Rectangle
