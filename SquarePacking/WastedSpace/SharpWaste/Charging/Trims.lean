module

public import SquarePacking.WastedSpace.SharpWaste.Charging.CommonCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choose the split and contact trims before the board

Taking δ at most ρη makes the loss from holes and short contacts
linear in ρ. No window count, total duration or transverse width
enters this choice.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {A M J τ ρ η κ δ : ℝ}

def priceSlope (A M J : ℝ) :=
  2 * (M * (65 + (4 * patchCount + 2) * A) + 2 * J) * (diskArea 10).toReal

theorem trim_error (ha : 0 < A) (hm : 0 < M) (hj : 0 < J)
    (h : Accuracy τ ρ η κ) (hd : δ ≤ ρ * η) :
    excess A M J ρ η δ ≤ priceSlope A M J * ρ := by
  have hr := h.split
  have he := h.trim
  have ue := h.bounds.1
  have de : δ ≤ ρ := hd.trans
    (mul_le_of_le_one_right hr.le (by linarith [h.small,h.narrow]))
  have hole : holeFactor η δ ≤ 65 * ρ := by
    have a : 64 * δ / η ≤ 64 * ρ := (div_le_iff₀ he).mpr (by linarith)
    unfold holeFactor
    linarith
  have localBound : localLoss A M J ρ η δ ≤
      (M * (65 + (4 * patchCount + 2) * A) + 2 * J) * ρ := by
    unfold localLoss
    linarith only [mul_le_mul_of_nonneg_left hole hm.le,
      mul_le_mul_of_nonneg_right (show η ≤ ρ by linarith) (mul_nonneg hm.le ha.le),
      mul_le_mul_of_nonneg_right de hj.le]
  unfold excess priceSlope
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left localBound
    (show (0 : ℝ) ≤ 2 by norm_num)) (ENNReal.toReal_nonneg (a := diskArea 10))).trans_eq (by ring)

theorem choose_trims (ha : 0 < A) (hm : 0 < M) (hj : 0 < J) {u : ℝ} (hu : 0 < u) :
    ∃ τ ρ η κ : ℝ, Accuracy τ ρ η κ ∧ 0 < κ ∧
      ∀ δ : ℝ, δ ≤ ρ * η → τ + excess A M J ρ η δ ≤ u := by
  have nn := patchCount_nn
  have ns : 0 ≤ priceSlope A M J := by unfold priceSlope; positivity
  let τ := min 1 (u / 2)
  let ρ := min (τ / 32) (τ / (1 + priceSlope A M J))
  have ht : 0 < τ := by unfold τ; positivity
  have hr : 0 < ρ := by unfold ρ; positivity
  have acc : Accuracy τ ρ (τ * ρ / 384) (τ / 4) :=
    ⟨ht,min_le_left ..,hr,by linarith [show ρ ≤ τ / 32 from min_le_left ..],
      by positivity,by linarith,by positivity,by linarith⟩
  refine ⟨_,_,_,_,acc,by positivity,fun δ hd => ?_⟩
  have le := (le_div_iff₀ (by positivity : 0 < 1 + priceSlope A M J)).mp
    (show ρ ≤ τ / (1 + priceSlope A M J) from min_le_right ..)
  linarith only [hr,le,trim_error ha hm hj acc hd,show τ ≤ u / 2 from min_le_right ..]

end SquarePacking.WastedSpace.SharpWaste.Charging
