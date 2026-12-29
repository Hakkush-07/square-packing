module

public import SquarePacking.Deficiency.StripCover.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying the interface price by averaging over one common cut

A small error proportional to the absolute row shift can be absorbed
into the clipping loss. At coincident phases this error vanishes.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered

def debit (w v A B d u z : ℝ) :=
  max 0 (d - (A * saw z w - B * saw z v) - u * |saw z w - saw z v|)

theorem debit_integrable (w v A B d u : ℝ) : Integrable (debit w v A B d u) unitPeriod :=
  (integrable_const _).sup (((integrable_const d).sub
    (((saw_integrable w).const_mul A).sub ((saw_integrable v).const_mul B))).sub
      ((shift_integral w v).1.const_mul u))

private theorem debit_mean (w v A B d u : ℝ) :
    let p := Int.fract (w - v)
    d - u * (2 * p * (1 - p)) ≤ ∫ z, debit w v A B d u z ∂unitPeriod := by
  intro p
  have i : Integrable (fun z => A * saw z w - B * saw z v) unitPeriod :=
    ((saw_integrable w).const_mul A).sub ((saw_integrable v).const_mul B)
  have j : Integrable (fun z => d - (A * saw z w - B * saw z v)) unitPeriod :=
    (integrable_const d).sub i
  have b : (∫ z, d - (A * saw z w - B * saw z v) - u * |saw z w - saw z v| ∂unitPeriod) ≤
      ∫ z, debit w v A B d u z ∂unitPeriod :=
    integral_mono (j.sub ((shift_integral w v).1.const_mul u)) (debit_integrable ..)
      (fun z => le_max_right ..)
  rw [integral_sub j ((shift_integral w v).1.const_mul u), integral_sub (integrable_const _) i,
    integral_sub ((saw_integrable w).const_mul A) ((saw_integrable v).const_mul B),
    mean_const, integral_const_mul, integral_const_mul B, integral_const_mul u,
    saw_mean, saw_mean, (shift_integral w v).2] at b
  simpa only [mul_zero, sub_zero] using b

variable {w v A B d u R t κ : ℝ}

/-- The center displacement d is a signed quantity. No positivity
assumption on it, or lower bound on a nonzero offset, is needed. -/
theorem offset_price (nt : 0 ≤ t) (nu : 0 ≤ u) (nr : 0 ≤ R)
    (nk : 0 ≤ κ) (sk : κ ≤ 1) (clip : 6 * u ≤ κ * t)
    (ordered : ∀ z, A * saw z w - B * saw z v ≤ d + u * |saw z w - saw z v| + R) :
    (1 - κ) * price (Int.fract (w - v)) (Ordered.clip t A) (Ordered.clip t B) ≤
      2 * (∫ z, debit w v A B d u z ∂unitPeriod) + 2 * R := by
  let p := Int.fract (w - v)
  let b := u * (2 * p - 1)
  have hp : 0 ≤ p := Int.fract_nonneg _
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr (Int.fract_lt_one _).le
  have h : price p (A - b) (B - b) ≤ 2 * (d + u * (2 * p * (1 - p)) + R) := by
    apply (price_isLUB w v _ _).2
    rintro _ ⟨z, rfl⟩
    have l := ordered z
    rw [saw_shift] at l
    unfold b p
    linarith only [l]
  have paid : d - u * (2 * p * (1 - p)) ≤ _ := debit_mean w v A B d u
  have nn : 0 ≤ 2 * (∫ z, debit w v A B d u z ∂unitPeriod) + 2 * R :=
    add_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ => le_max_left ..))
      (by positivity)
  change (1 - κ) * price p _ _ ≤ _
  rw [price, sub_sub_sub_cancel_right] at h
  split at h
  · rename_i zero
    rw [zero] at paid ⊢
    rw [zero] at h
    apply le_trans (mul_le_of_le_one_left ((abs_nonneg _).trans
      (magnitude_le_price le_rfl zero_lt_one _ _)) (by linarith : 1 - κ ≤ 1))
    exact (snapped_price nt A B).trans (by linarith only [h, paid])
  rename_i ne
  apply price_estimate (q := 1 - p) (lt_of_le_of_ne hp (Ne.symm ne)) hq (by ring)
    nt nk sk clip nn
  · unfold b at h
    linarith only [(le_max_left _ _).trans h, paid, mul_nonneg nu (sq_nonneg p)]
  · unfold b at h
    linarith only [(le_max_right _ _).trans h, paid, mul_nonneg nu (sq_nonneg (1 - p))]

end SquarePacking.Deficiency.StripCover
