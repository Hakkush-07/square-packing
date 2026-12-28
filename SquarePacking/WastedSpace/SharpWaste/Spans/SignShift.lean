module

public import SquarePacking.WastedSpace.SharpWaste.Spans.SampleLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Opposite translations on the two sign groups

The groups cannot meet even after moving in opposite directions.
Their images lie on disjoint plateaux, so their combined marginal
has density at most one.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {f g w : ℝ → ℝ} {S : Set ℝ} {L J x a b T η ε σ h : ℝ}

def signShift (f : ℝ → ℝ) (h t : ℝ) := if 0 ≤ f t then t + h else t + -h

theorem SampleLine.plateau (r : SampleLine f g w S x a b T η ε σ L J)
    (px : 0 < x) (ph : 0 < η) {t z : ℝ} (m : t ∈ S) (near : |z - t| ≤ J) :
    (0 ≤ f t ∧ mask (η / x ^ 12) f z = 1) ∨
      (f t < 0 ∧ mask (η / x ^ 12) (-f) z = 1) :=
  sign_plateau (by positivity) (r.angles t m).1 (r.stable t m z near)

theorem SampleLine.shifted (r : SampleLine f g w S x a b T η ε σ L J)
    (px : 0 < x) (ph : 0 < η) (small : |h| ≤ J) {t : ℝ} (m : t ∈ S) :
    (0 ≤ f t ∧ mask (η / x ^ 12) f (signShift f h t) = 1) ∨
      (f t < 0 ∧ mask (η / x ^ 12) (-f) (signShift f h t) = 1) := by
  apply r.plateau px ph m
  unfold signShift
  split <;> simpa only [add_sub_cancel_left,abs_neg] using small

theorem SampleLine.inj (r : SampleLine f g w S x a b T η ε σ L J)
    (px : 0 < x) (ph : 0 < η) (small : |h| ≤ J) : InjOn (signShift f h) S := by
  intro t mt u mu eq
  have d := r.masks.disjoint (signShift f h u)
  have a1 := r.shifted px ph small mt
  have a2 := r.shifted px ph small mu
  rw [eq] at a1
  rcases a1 with ⟨p,q⟩|⟨p,q⟩ <;> rcases a2 with ⟨v,z⟩|⟨v,z⟩
  · simpa [signShift,p,v] using eq
  · linarith
  · linarith
  · simpa [signShift,not_le.mpr p,not_le.mpr v] using eq

theorem SampleLine.measurable_shift (r : SampleLine f g w S x a b T η ε σ L J) (h : ℝ) :
    Measurable (signShift f h) :=
  Measurable.ite (measurableSet_le measurable_const r.rate.cont.measurable)
    (measurable_id.add_const h) (measurable_id.add_const (-h))

theorem SampleLine.shift_integral (r : SampleLine f g w S x a b T η ε σ L J)
    (px : 0 < x) (ph : 0 < η) (small : |h| ≤ J) {q : ℝ → ℝ≥0∞} (mq : Measurable q) :
    (∫⁻ t in S, q (signShift f h t)) ≤ ∫⁻ t, q t := by
  let u := mask (η / x ^ 12) f
  let v := mask (η / x ^ 12) (-f)
  let A := fun t => ENNReal.ofReal (u t) * q t
  let B := fun t => ENNReal.ofReal (v t) * q t
  have m : Measurable A := r.masks.pos.cont.measurable.ennreal_ofReal.mul mq
  have bound : (∫⁻ t in S, q (signShift f h t)) ≤ ∫⁻ t, A (t + h) + B (t + -h) := by
    refine le_trans ?_ (setLIntegral_le_lintegral S _)
    apply setLIntegral_mono' r.measurable
    intro t ht
    rcases r.shifted px ph small ht with ⟨p,e⟩|⟨p,e⟩
    · apply le_add_right
      rw [signShift,ite_eq_left p] at e ⊢
      simp only [A,u,e,ENNReal.ofReal_one,one_mul,le_refl]
    apply le_add_left
    rw [signShift,ite_eq_right (not_le.mpr p)] at e ⊢
    simp only [B,v,e,ENNReal.ofReal_one,one_mul,le_refl]
  rw [lintegral_add_left (show Measurable (fun t => A (t + h)) from
    m.comp (measurable_id.add_const _)),lintegral_add_right_eq_self,
    lintegral_add_right_eq_self,← lintegral_add_left m] at bound
  apply bound.trans
  apply lintegral_mono
  intro t
  dsimp only [A,B,u,v]
  rw [← add_mul,← ENNReal.ofReal_add (r.masks.pos.range t).1 (r.masks.neg.range t).1]
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (r.masks.disjoint t)) _).trans
    (by rw [ENNReal.ofReal_one,one_mul])
end SquarePacking.WastedSpace.SharpWaste.Spans
