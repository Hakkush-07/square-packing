module

public import SquarePacking.Deficiency.ColumnPitch.Alignment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed oscillation and the energy from one trace

The path can vary with x and need not pass through a tile. All that
is used is the integral of its squared field on the common trace. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover WastedSpace.SharpWaste

def traceEnergy {n k : ℕ} (P : Packing (Fin n) k k) (δ : ℝ) (Y : ℝ → ℝ) (x : ℝ) :=
  |signedField P.pinwheelCompletion δ (x, Y x)| ^ 2

variable {n k j : ℕ} {P : Packing (Fin n) k k} {l u B δ C : ℝ} {col : Fin n → ℕ}
  {Y : ℝ → ℝ}

theorem trace_integrable (P : Packing (Fin n) k k) (pd : 0 < δ)
    (cy : Continuous Y) : IntegrableOn (traceEnergy P δ Y) (Icc (0 : ℝ) k) := by
  have hd := P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have cf := (contDiff_signedField P.pinwheelCompletion hd pd).continuous
  exact ((cf.comp (continuous_id'.prodMk cy)).abs.pow 2).integrableOn_Icc

namespace Aligned

variable (D : Aligned P l u B col) (lines : OnLines P l u δ C) (low : B ≤ δ / 2)
include D lines low

/-- Each pair pays at most the integrated line cost on its own half-column. -/
theorem oscillation (hj : j < k) {i r : Fin n}
    (hi : i ∈ group P l u col j) (hr : r ∈ group P l u col j) :
    |(P.tile i).signedAngle - (P.tile r).signedAngle| ≤ 4 * C * load P l u j := by
  have hy : (P.tile i).center.2 ∈ buffer l u := by
    obtain ⟨a, b⟩ := (Finset.mem_filter.mp hi).2.1
    exact ⟨by linarith, by linarith⟩
  have cost := (density_eq P l u).1.mono_set (half_subset hj)
  have cmp (x) (hx : x ∈ half j) :
      |(P.tile i).signedAngle - (P.tile r).signedAngle| ≤ 2 * C * lineCost P l u x := by
    apply (abs_sub_le _ (signedField P.pinwheelCompletion δ (x, (P.tile i).center.2)) _).trans
    rw [abs_sub_comm _ (P.tile r).signedAngle]
    linarith only [D.compare lines low hj hi hx hy, D.compare lines low hj hr hx hy]
  have h := setIntegral_mono_on (integrableOn_const (show volume (half j) ≠ ∞ from
    measure_Icc_lt_top.ne)) (cost.const_mul (2 * C)) measurableSet_Icc cmp
  rw [setIntegral_const, smul_eq_mul, half_width, integral_const_mul] at h
  unfold load
  linarith only [h]

variable {t : ℕ → ℝ} (peak : Peaks P l u col t) (pos : 0 < C)
  (path : ∀ x ∈ Icc (0 : ℝ) k, Y x ∈ buffer l u)

include peak pos path

private theorem one_point (hj : j < k) {x : ℝ} (hx : x ∈ half j) :
    |t j| ^ 2 ≤ traceEnergy P δ Y x + 2 * B * C * lineCost P l u x := by
  have nn := mul_nonneg pos.le (lineCost_nn P l u x)
  have bound : |t j| ≤ |signedField P.pinwheelCompletion δ (x, Y x)| +
      C * lineCost P l u x := by
    rcases peak.witness j with ⟨eq, _⟩ | ⟨i, hi, eq⟩
    · rw [eq, abs_zero]
      exact add_nonneg (abs_nonneg _) nn
    rw [eq, add_comm]
    have h := D.compare lines low hj hi hx (path x (half_subset hj hx))
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)
  unfold traceEnergy
  linarith only [sq_nonneg (|t j| - |signedField P.pinwheelCompletion δ (x, Y x)|),
    mul_le_mul_of_nonneg_left bound (abs_nonneg (t j)),
    mul_le_mul_of_nonneg_right (D.cap peak hj) nn]

theorem energy (fi : IntegrableOn (traceEnergy P δ Y) (Icc (0 : ℝ) k)) :
    (∑ j ∈ Finset.range k, |t j| ^ 2) ≤
      2 * (∫ x in Icc (0 : ℝ) k, traceEnergy P δ Y x) + 4 * B * C * density P l u := by
  let f := fun x => traceEnergy P δ Y x + 2 * B * C * lineCost P l u x
  have integ : IntegrableOn f (Icc (0 : ℝ) k) := fi.add ((density_eq P l u).1.const_mul (2 * B * C))
  have nn : ∀ x, 0 ≤ f x := fun x => add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two D.nn) pos.le) (lineCost_nn P l u x))
  have col_bound (i) (hi : i ∈ Finset.range k) : |t i| ^ 2 ≤ 2 * ∫ x in half i, f x := by
    have ik := Finset.mem_range.mp hi
    have h := setIntegral_mono_on (integrableOn_const (show volume (half i) ≠ ∞ from
      measure_Icc_lt_top.ne)) (integ.mono_set (half_subset ik)) measurableSet_Icc
      (fun _ hx => D.one_point lines low peak pos path ik hx)
    rw [setIntegral_const, smul_eq_mul, half_width] at h
    linarith only [h]
  apply (Finset.sum_le_sum col_bound).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (half_sum integ nn) zero_le_two).trans_eq
  unfold f
  rw [integral_add fi ((density_eq P l u).1.const_mul (2 * B * C)), integral_const_mul,
    (density_eq P l u).2]
  ring

end Aligned

end SquarePacking.Deficiency.ColumnPitch
