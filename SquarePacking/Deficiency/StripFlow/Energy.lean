module

public import SquarePacking.Deficiency.StripFlow.Exit
import SquarePacking.WastedSpace.GridThreshold.AxialTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy on the selected path

The secant source is nonnegative, so the exit estimate controls
every earlier section as well as the integral of the squared angle. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripFlow

open WastedSpace.SharpWaste

namespace Transport

variable {n k : ℕ} {P : Packing (Fin n) k k} (T : Transport P)
  {y H e t : ℝ}

def rate (y t : ℝ) := windowSource P.pinwheelCompletion cap .horizontal (T.path y t, t)

theorem continuous_rate (y : ℝ) : Continuous (T.rate y) :=
  (window_source_regular (P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    cap_pos cap_small .horizontal).1.continuous.comp
      ((T.F.continuous_trajectory y).prodMk continuous_id')

theorem rate_bound (y t : ℝ) : |T.angle y t| ^ 2 ≤ 2 * T.rate y t := by
  have h := (signed_bound (P.pinwheelCompletion_disjoint (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) cap_pos (t, T.path y t)).trans (by norm_num [cap] : cap ≤ 1)
  have est := WastedSpace.GridTile.sq_div_two_le_secant_sub_one h
  rw [one_div] at est
  rw [sq_abs]
  change T.angle y t ^ 2 / 2 ≤ T.rate y t at est
  linarith only [est]

theorem rate_nn (y t : ℝ) : 0 ≤ T.rate y t := by
  linarith only [T.rate_bound y t, sq_nonneg |T.angle y t|]

theorem source_eq (y : ℝ) (ht : t ∈ times k) :
    T.source y t = ∫ u in Icc (-5) t, T.rate y u := by
  rw [source, sourceIntegral, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  rfl

namespace Good

variable {T} (g : T.Good y H e)
include g

theorem source_bound (short : 16 * (k + 10 : ℝ) * e ^ 2 ≤ 1) (ht : t ∈ times k) :
    |T.source y t| ≤ e := by
  have final := (le_abs_self _).trans (g.source_small short)
  rw [T.source_eq y (right_mem_Icc.mpr (duration k))] at final
  rw [T.source_eq y ht, abs_of_nonneg (integral_nonneg (T.rate_nn y))]
  exact (setIntegral_mono_set (T.continuous_rate y).integrableOn_Icc
    (ae_of_all _ (T.rate_nn y)) (Filter.Eventually.of_forall (Icc_subset_Icc le_rfl ht.2))).trans
      final

theorem energy (short : 16 * (k + 10 : ℝ) * e ^ 2 ≤ 1) :
    (∫ t in times k, |T.angle y t| ^ 2) ≤ 2 * e := by
  have h := (le_abs_self _).trans (g.source_small short)
  rw [T.source_eq y (right_mem_Icc.mpr (duration k))] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h zero_le_two)
  rw [← integral_const_mul]
  exact integral_mono ((T.continuous_angle y).abs.pow 2).integrableOn_Icc
    ((T.continuous_rate y).integrableOn_Icc.const_mul 2) (T.rate_bound y)

end Good

end Transport

end SquarePacking.Deficiency.StripFlow
