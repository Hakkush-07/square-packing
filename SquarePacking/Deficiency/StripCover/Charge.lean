module

public import SquarePacking.Deficiency.StripCover.Weights
public import SquarePacking.Deficiency.StripCover.Offset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common cut pays the price at each interface -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered Window

variable {N : ℕ} {L R : Stack} {X m ε : ℝ}

def charge (W : Window N) (L R : Stack) (X u : ℝ) :=
  debit L.phase R.phase (L.tilt W) (R.tilt W) (R.offset W X (-1) - L.offset W X 1) u

theorem charge_integrable (W : Window N) (L R : Stack) (X u : ℝ) :
    Integrable (charge W L R X u) unitPeriod := debit_integrable ..

/-- The first bound is pointwise in the cut. Only the second needs
the average over all cuts. Thus we never need to integrate a moving
tile selection. -/
theorem Interface.charge_bounds (J : Interface L R N X m ε) (W : Window N)
    {H u t κ : ℝ} (nh : 0 ≤ H) (wh : ∀ y, W.weight y ≤ H)
    (cost : W.rate * R.variation N X (-1) ≤ u)
    (nt : 0 ≤ t) (nu : 0 ≤ u) (nk : 0 ≤ κ) (sk : κ ≤ 1) (small : 6 * u ≤ κ * t) :
    (∀ z, charge W L R X u z ≤ R.trace W X (-1) z - L.trace W X 1 z + trimCost L R N ε H) ∧
    (1 - κ) * price (Int.fract (L.phase - R.phase))
      (clip t (L.tilt W)) (clip t (R.tilt W)) ≤
      2 * (∫ z, charge W L R X u z ∂unitPeriod) + 2 * trimCost L R N ε H := by
  have bound := J.weighted W nh wh cost
  constructor
  · intro z
    obtain ⟨a, _, b⟩ := bound z
    unfold charge debit
    exact max_le (by linarith only [a]) (by linarith only [b])
  have nn : 0 ≤ trimCost L R N ε H := by
    have pos := J.pos
    unfold trimCost Stack.slopes
    positivity
  apply offset_price nt nu nn nk sk small
  intro z
  linarith only [(bound z).2.1]

/-- The two faces use the very same row and the very same tilt.
Only the horizontal projection loss remains. -/
theorem Stack.projection (S : Stack) (W : Window N) (X z A e : ℝ)
    (cap : ∀ j ≤ N, (S.tile j).inclination ≤ |A| + e) :
    2 * (S.trace W X (-1) z - S.trace W (X + 1) 1 z) ≤ A ^ 2 + e * (2 * |A| + e) := by
  have h := W.mass _ ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩
  change (∑ j ∈ Finset.range N, W.weight (label z j)) = 1 at h
  unfold trace
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range N, W.weight (label z j) * (|A| + e) ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      let q := S.atCut z j
      have le : q.inclination ≤ |A| + e := cap _ (S.index_le hj z)
      have step := pow_le_pow_left₀ q.inclination_nonneg le 2
      rw [← q.abs_signedAngle, sq_abs] at step
      rw [← mul_sub, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (W.positive _)
      change 2 * ((faceX q (-1) - X + saw z S.phase * slope q) -
        (faceX q 1 - (X + 1) + saw z S.phase * slope q)) ≤ _
      unfold faceX
      linarith only [step, Real.one_sub_sq_div_two_le_cos (x := q.signedAngle)]
    _ = _ := by rw [← Finset.sum_mul, h, one_mul, add_sq, sq_abs]; ring

end SquarePacking.Deficiency.StripCover
