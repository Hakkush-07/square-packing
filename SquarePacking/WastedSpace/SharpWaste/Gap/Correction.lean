module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Secants
public import SquarePacking.WastedSpace.SharpWaste.Typical.Tiles
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Angles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the high width from the phase speed
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

/-- The coefficient here is exactly the speed in the high frame. -/
def highBit (γ u : ℝ) : ℝ := if u = γ then 1 else 0

def clockCorrection (γ u : ℝ) := (cos u)⁻¹ - 1 - (1 - cos γ) * highBit γ u

theorem secant_diff {u v b : ℝ} (hu : u ∈ Icc 0 b) (hv : v ∈ Icc 0 b)
    (hb : b ≤ 1 / 2) : |(cos u)⁻¹ - (cos v)⁻¹| ≤ 2 * b * |u - v| := by
  have p := hu.1.trans hu.2
  have k : 2 * b ^ 3 ≤ b := by
    nlinarith [mul_le_mul_of_nonneg_left (show b ^ 2 ≤ 1 / 4 by nlinarith) p]
  rw [abs_le]
  have a := (le_max_left ..).trans (sharp_secant hv hu hb)
  have c := (le_max_left ..).trans (sharp_secant hu hv hb)
  rw [abs_sub_comm v u] at c
  exact ⟨neg_le.mp (by
    rw [neg_sub]
    exact c.trans (mul_le_mul_of_nonneg_right (by linarith [hu.2,hv.2]) (abs_nonneg _))),
    a.trans (mul_le_mul_of_nonneg_right (by linarith [hu.2,hv.2]) (abs_nonneg _))⟩

private theorem high_low {t γ u : ℝ} (pg : 0 < γ) (sg : γ ≤ 1 / 2)
    (sep : 2 * t ≤ γ) (hu : u ∈ Icc 0 t) :
    |clockCorrection γ γ - clockCorrection γ u| ≤ 4 * (t + γ ^ 2) * |γ - u| := by
  have nt := hu.1.trans hu.2
  have ne : u ≠ γ := by linarith [hu.2]
  have low := secant_diff hu (left_mem_Icc.mpr nt) (by linarith)
  rw [cos_zero,inv_one,sub_zero,abs_of_nonneg hu.1] at low
  have cg : 1 / 2 ≤ cos γ := by nlinarith [one_sub_sq_div_two_le_cos (x := γ)]
  have diff : |(cos γ)⁻¹ - 1 - (1 - cos γ)| ≤ γ ^ 3 := by
    have pos : 0 < cos γ := by linarith
    rw [show (cos γ)⁻¹ - 1 - (1 - cos γ) = (1 - cos γ)^2 / cos γ by field_simp,
      abs_of_nonneg (by positivity),div_le_iff₀ pos]
    have e := pow_le_pow_left₀ (sub_nonneg.mpr (cos_le_one γ))
      (show 1 - cos γ ≤ γ ^ 2 / 2 by linarith [one_sub_sq_div_two_le_cos (x := γ)]) 2
    linarith [pow_nonneg pg.le 3,mul_le_mul_of_nonneg_left sg (pow_nonneg pg.le 3),
      mul_le_mul_of_nonneg_left cg (pow_nonneg pg.le 3)]
  simp only [clockCorrection,highBit,ite_true,ite_eq_right ne,mul_one,mul_zero,sub_zero]
  rw [abs_of_nonneg (show 0 ≤ γ - u by linarith [hu.2])]
  apply (abs_sub ..).trans ((add_le_add diff low).trans ?_)
  have s : 0 ≤ γ - 2 * u := by linarith [hu.2]
  linarith [mul_nonneg nt s,mul_nonneg (sq_nonneg γ) s,pow_nonneg pg.le 3,
    mul_nonneg nt hu.1]

/-- Subtracting the high width leaves a Lipschitz constant of order
the low tilt, even for a pair with just one high endpoint. -/
theorem correction_diff {t γ u v : ℝ} (pg : 0 < γ) (sg : γ ≤ 1 / 2)
    (sep : 2 * t ≤ γ) (hu : u ∈ Icc 0 t ∨ u = γ) (hv : v ∈ Icc 0 t ∨ v = γ) :
    |clockCorrection γ u - clockCorrection γ v| ≤ 4 * (t + γ ^ 2) * |u - v| := by
  rcases hu with hu|rfl
  · rcases hv with hv|rfl
    · have nt := hu.1.trans hu.2
      simp only [clockCorrection,highBit,ite_eq_right (show u ≠ γ by linarith [hu.2]),
        ite_eq_right (show v ≠ γ by linarith [hv.2]),mul_zero,sub_zero,sub_sub_sub_cancel_right]
      exact (secant_diff hu hv (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
    rw [abs_sub_comm,abs_sub_comm u]
    exact high_low pg sg sep hu
  rcases hv with hv|rfl
  · exact high_low pg sg sep hv
  simp

/-- Smoothing is charged only at the two endpoints. -/
theorem local_correction {t γ u v a b : ℝ} (pg : 0 < γ) (sg : γ ≤ 1 / 2)
    (nt : 0 ≤ t) (sep : 2 * t ≤ γ)
    (hu : u ∈ Icc 0 t ∨ u = γ) (hv : v ∈ Icc 0 t ∨ v = γ)
    (ha : a ∈ Icc 0 (1 / 2 : ℝ)) (hb : b ∈ Icc 0 (1 / 2 : ℝ)) :
    |((cos a)⁻¹ - 1 - (1 - cos γ) * highBit γ u) -
      ((cos b)⁻¹ - 1 - (1 - cos γ) * highBit γ v)| ≤
      4 * (t + γ ^ 2) * |a - b| + 4 * |a - u| + 4 * |b - v| := by
  have sub {z : ℝ} (h : z ∈ Icc 0 t ∨ z = γ) : z ∈ Icc 0 (1 / 2 : ℝ) := by
    rcases h with h|rfl
    · exact ⟨h.1,by linarith [h.2]⟩
    exact ⟨pg.le,sg⟩
  have small : 4 * (t + γ ^ 2) ≤ 3 := by nlinarith
  have d : |u - v| ≤ |a - u| + |a - b| + |b - v| := by
    linarith [abs_sub_le u a v,abs_sub_le a b v,abs_sub_comm u a]
  have mid := (correction_diff pg sg sep hu hv).trans
    (mul_le_mul_of_nonneg_left d (by positivity))
  unfold clockCorrection at mid
  rw [abs_le] at mid ⊢
  have h := abs_le.mp (secant_diff ha (sub hu) le_rfl)
  have k := abs_le.mp (secant_diff hb (sub hv) le_rfl)
  have e := mul_le_mul_of_nonneg_right small (abs_nonneg (a-u))
  have f := mul_le_mul_of_nonneg_right small (abs_nonneg (b-v))
  constructor <;> linarith only [mid.1,mid.2,h.1,h.2,k.1,k.2,e,f]

end SquarePacking.WastedSpace.SharpWaste.Gap
