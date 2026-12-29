module

public import SquarePacking.Deficiency.OrderedCover.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Length discarded by strip selection and by gap transfer

Fix M before taking k large. This pays for the transport term with
half of the requested fraction. The two other terms are sublinear. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open Filter

namespace Parameters

variable (P : Parameters) {c ε A : ℝ}

theorem discard (pε : 0 < ε) (pA : 0 < A) (rel : P.M * ε = 2 * P.C * c) :
    ∀ᶠ k in atTop, ∀ {w : ℝ}, 0 ≤ w → w ≤ allowance c k →
      ∀ {U V : Set ℝ}, volume U ≤ ENNReal.ofReal (16 * height k + P.C * w / P.e k) →
        volume V ≤ ENNReal.ofReal (A * w / power (-1) k) →
        volume (U ∪ V) ≤ ENNReal.ofReal (ε * k) := by
  have minor := ((height_order.scale 16).relax 37 (by decide)).add
    ((Rate.base 37).scale (A * c))
  filter_upwards [minor.small 96 (by decide) (half_pos pε),
    eventually_gt_atTop (0 : ℕ)] with k small hk
  rw [power_full] at small
  intro w nw hw U V hu hv
  have nc := zero_le_one.trans P.pc
  have pe := P.e_pos hk
  have pt := power_pos (-1) hk
  have flow : P.C * w / P.e k ≤ ε / 2 * k := by
    apply (div_le_iff₀ pe).mpr
    apply (mul_le_mul_of_nonneg_left hw nc).trans_eq
    calc
      P.C * allowance c k = P.M * ε / 2 * (power 96 k * power (-60) k) := by
        rw [rel, ← power_add _ _ hk, show (96 : ℤ) + -60 = 36 by decide, allowance]
        ring
      _ = _ := by rw [power_full, e]; ring
  have gap : A * w / power (-1) k ≤ A * c * power 37 k := by
    apply (div_le_iff₀ pt).mpr
    apply (mul_le_mul_of_nonneg_left hw pA.le).trans_eq
    rw [mul_assoc (A * c), ← power_add _ _ hk, show (37 : ℤ) + -1 = 36 by decide, allowance,
      mul_assoc]
  apply (measure_union_le U V).trans
  apply (add_le_add hu hv).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [small, flow, gap])

end Parameters

end SquarePacking.Deficiency.OrderedCover
