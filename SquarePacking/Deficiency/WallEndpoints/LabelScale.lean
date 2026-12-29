module

public import SquarePacking.Deficiency.WallEndpoints.Horizon
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Small parameters for the path tests

A single auxiliary scale u = √e suffices for the incoming costs,
the width estimate on a shifted pair, and flatness of the phases. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste

open Filter

theorem label_scales {t : ℝ} (pt : 0 < t) (H Y : ℝ) :
    ∀ᶠ E : ℝ in atTop,
      let δ := E ^ (-1 / 12 : ℝ)
      let u := E ^ (-1 / 6 : ℝ)
      let e := E ^ (-1 / 3 : ℝ)
      1 ≤ E ∧ 0 < δ ∧ δ ≤ slopeCutoffAngle ∧ 0 < u ∧ u ≤ 1 / 2 ∧ 1 ≤ E * u ∧
      u ≤ δ / 2 ∧ u ^ 2 = e ∧ 0 < e ∧ e ≤ t ∧ H * e ≤ δ / 2 ∧ Y * e ≤ 1 := by
  have small (r c : ℝ) (hr : r < 0) {b : ℝ} (hb : 0 < b) :
      ∀ᶠ E : ℝ in atTop, c * E ^ r ≤ b := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).const_mul c
    rw [neg_neg, mul_zero] at h
    exact h.eventually (ge_mem_nhds hb)
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    small (-1 / 12) 1 (by norm_num) slopeCutoffAngle_pos,
    small (-1 / 6) 1 (by norm_num) half,
    small (-1 / 12) 1 (by norm_num) half,
    small (-1 / 3) 1 (by norm_num) pt, small (-1 / 4) H (by norm_num) half,
    small (-1 / 3) Y (by norm_num) zero_lt_one] with E one hs su cut tiny rate pad
  have pos : 0 < E := zero_lt_one.trans_le one
  have pd := Real.rpow_pos_of_pos pos (-1 / 12 : ℝ)
  have pu := Real.rpow_pos_of_pos pos (-1 / 6 : ℝ)
  refine ⟨one, pd, by simpa using hs, pu, by simpa using su, ?_, ?_, ?_,
    Real.rpow_pos_of_pos pos _, by simpa using tiny, ?_, pad⟩
  · have lower := Real.one_le_rpow one (by norm_num : (0 : ℝ) ≤ 1 + -1 / 6)
    rwa [Real.rpow_add pos, Real.rpow_one] at lower
  · have eq : E ^ (-1 / 6 : ℝ) = E ^ (-1 / 12 : ℝ) * E ^ (-1 / 12 : ℝ) := by
      rw [← Real.rpow_add pos]
      norm_num
    rw [eq]
    nlinarith
  · rw [← Real.rpow_mul_natCast pos.le]
    norm_num
  have eq : E ^ (-1 / 3 : ℝ) = E ^ (-1 / 4 : ℝ) * E ^ (-1 / 12 : ℝ) := by
    rw [← Real.rpow_add pos]
    norm_num
  rw [eq, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right rate pd.le).trans_eq (by ring)

theorem ratio {η : ℝ} (tol : 0 < η) (C : ℝ) :
    ∀ᶠ E : ℝ in atTop, C * E / E ^ (-1 / 6 : ℝ) ≤ η * (E / E ^ (-1 / 3 : ℝ)) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul C
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (ge_mem_nhds tol)] with E pe small
  have eq : E ^ (-1 / 3 : ℝ) = E ^ (-1 / 6 : ℝ) * E ^ (-1 / 6 : ℝ) := by
    rw [← Real.rpow_add pe]
    norm_num
  rw [eq]
  field_simp
  exact small

end SquarePacking.Deficiency.WallEndpoints
