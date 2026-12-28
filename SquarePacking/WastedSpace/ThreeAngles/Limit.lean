module

public import SquarePacking.WastedSpace.ThreeAngles.Coefficient
import Mathlib.Topology.Order.LiminfLimsup

/-! # Upper limit for the waste with three orientations -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.ThreeAngles

open Filter Real

/-- Divide by the power of the actual side. The relative error in
this normalization has order at most L^(-1/20) for fixed r. -/
theorem majorant {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (nhds (coefficientAt r)) ∧
      ∀ᶠ k : ℕ in atTop, orientationWaste 3 (k + r) / ((k : ℝ) + r) ^ (3 / 5 : ℝ) ≤ g k := by
  obtain ⟨C,_,K,h⟩ := three_orientation_profile_upper hr.le hu
  have grow : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp grow
  refine ⟨fun k => coefficientAt r + C * ((k : ℝ) + r) ^ (-(1 / 20) : ℝ), ?_, ?_⟩
  · simpa using (small.const_mul C).const_add (coefficientAt r)
  filter_upwards [eventually_ge_atTop K] with k hk
  have lp : 0 < (k : ℝ) + r := by positivity
  refine (div_le_div_of_nonneg_right (h k hk).2 (rpow_pos_of_pos lp (3 / 5)).le).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ (rpow_pos_of_pos lp _).ne', mul_div_assoc,
    ← rpow_sub lp, show (11 / 20 : ℝ) - 3 / 5 = -(1 / 20) by norm_num]
  rfl

theorem limsup_le {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    limsup (fun k : ℕ => orientationWaste 3 (k + r) / ((k : ℝ) + r) ^ (3 / 5 : ℝ)) atTop ≤
      (32 / 27 : ℝ) ^ (1 / 5 : ℝ) * FourAngles.coefficientAt r := by
  obtain ⟨_,up,bound⟩ := majorant hr hu
  rw [← coefficient_eq hu]
  refine (limsup_le_limsup bound ?_ up.isBoundedUnder_le).trans_eq up.limsup_eq
  apply isCoboundedUnder_le_of_le _ (x := (0 : ℝ))
  intro k
  obtain ⟨P,_⟩ := orientationPackingNumber_attained 3 (k + r)
  have eq : orientationWaste 3 (k + r) = P.waste := by simp [orientationWaste,Packing.waste]
  rw [eq]
  exact div_nonneg (P.waste_nonneg (by positivity) (by positivity)) (by positivity)

end SquarePacking.WastedSpace.ThreeAngles
