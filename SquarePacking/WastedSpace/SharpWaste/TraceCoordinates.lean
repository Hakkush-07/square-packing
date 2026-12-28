module

public import SquarePacking.WastedSpace.SharpWaste.AffinePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coordinates and integration along a horizontal trace

The reference angle is bounded by positivity of the probability kernel.
Hence the transverse coordinate along a physical horizontal trace
has slope at least one half before rescaling.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem abs_referenceField_le {ι : Type*} {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) (p : Point) :
    |referenceField tile p| ≤ Real.pi / 4 := by
  let w := angleWeight (-(Real.pi / 8)) (Real.pi / 8) ∘ tile
  let κ := fun x => orientationKernel (p - x)
  have hw (i : ι) : |w i| ≤ Real.pi / 4 := abs_angleWeight_le _ reference_offset_mem _
  have hi := integrable_kernel_mul_tileField tile hd w (by positivity) hw p
  have bound (x) : |κ x * tileField tile w x| ≤ κ x * (Real.pi / 4) := by
    have hk : 0 ≤ κ x := orientationKernel_nonneg _
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (abs_tileField_le tile hd w (by positivity) hw x) hk
  rw [referenceField, angleAverage, averagedTileField_eq]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono hi.abs ((integrable_orientationKernel_sub p).mul_const _) bound).trans_eq
  rw [integral_mul_const, integral_orientationKernel_sub, one_mul]

theorem cos_referenceAngle_ge {ι : Type*} {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (z : Point) {r : ℝ} (hr : 0 < r) :
    1 / 2 ≤ Real.cos (referenceAngle tile z r) := by
  have cmp := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (C := Real.pi / 4)
    (compact_box z r).measure_lt_top
    (f := referenceField tile) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact abs_referenceField_le hd p)
  rw [Real.norm_eq_abs, area_box z hr.le] at cmp
  have h : |referenceAngle tile z r| ≤ Real.pi / 4 := by
    rw [referenceAngle, boxMean, abs_div, abs_of_pos (by positivity : 0 < (2 * r) ^ 2),
      div_le_iff₀ (by positivity)]
    exact cmp
  rw [← Real.cos_pi_div_three, ← Real.cos_abs (referenceAngle tile z r)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  linarith [Real.pi_pos]

theorem coord_in_double_box (frame : UnitSquare) {r : ℝ} {p : Point}
    (hp : p ∈ box frame.center r) : frame.coord p ∈ box 0 (2 * r) := by
  obtain ⟨hx, hy⟩ := mem_box_iff.mp hp
  have term {u v : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ 1) : |u * v| ≤ r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
  have s := Real.abs_sin_le_one frame.angle
  have c := Real.abs_cos_le_one frame.angle
  simp only [mem_box_iff, Prod.fst_zero, Prod.snd_zero, sub_zero, UnitSquare.coord, two_mul]
  exact ⟨(abs_add_le ..).trans (add_le_add (term hx c) (term hy s)),
    (abs_add_le ..).trans (add_le_add (term ((abs_neg _).trans_le hx) s) (term hy c))⟩

/-- Integrate a nonnegative majorant along an affine parametrization of a
subinterval. No continuity is needed. -/
theorem integral_affine_segment_le {a b c d R : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (maps : MapsTo (fun x => c * x + d) (Icc a b) (spanI R)) {g : ℝ → ℝ}
    (ig : IntegrableOn g (spanI R)) (ng : ∀ x, 0 ≤ g x) :
    IntegrableOn (fun x => g (c * x + d)) (Icc a b) ∧
    c * (∫ x in Icc a b, g (c * x + d)) ≤ ∫ x in spanI R, g x := by
  have ord : c * a + d ≤ c * b + d := by gcongr
  have sub : Icc (c * a + d) (c * b + d) ⊆ spanI R :=
    Icc_subset_Icc (maps (left_mem_Icc.mpr hab)).1 (maps (right_mem_Icc.mpr hab)).2
  have localInt := ig.mono_set sub
  constructor
  · have hi : IntervalIntegrable g volume (c * a + d) (c * b + d) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ord).mpr localInt
    have h := (hi.comp_add_right d).comp_mul_left (c := c)
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
    simpa only [add_sub_cancel_right, mul_div_cancel_left₀ _ hc.ne'] using h
  · apply le_trans _ (setIntegral_mono_set ig (ae_of_all _ ng)
      (Filter.Eventually.of_forall sub))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_add,
      intervalIntegral.integral_of_le ord, integral_Icc_eq_integral_Ioc]

end SquarePacking.WastedSpace.SharpWaste
