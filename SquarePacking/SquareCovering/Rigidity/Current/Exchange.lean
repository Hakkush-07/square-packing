module

public import SquarePacking.SquareCovering.Rigidity.Current.Translations
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving angle coefficients through a smooth average -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {d : TransportDirection} {m : ℕ} {k b : Point → ℝ} {u : Point → E} {A B : ℝ}

def act (k : Point → ℝ) (u : Point → E) (z : Point) :=
  ∫ w, k w • u (z - w)

omit [CompleteSpace E] in
theorem act_eq (k : Point → ℝ) (u : Point → E) (z : Point) :
    act k u z = ∫ p, k (z - p) • u p := by
  rw [act, ← integral_sub_left_eq_self (fun w => k w • u (z - w)) volume z]
  simp only [sub_sub_cancel]

omit [CompleteSpace E] in
theorem smooth_eq (d : TransportDirection) (m : ℕ) (u : Point → E) :
    smooth d m u = act (profile d m) u := by
  funext p
  exact (act_eq ..).symm

def gradient (d : TransportDirection) (m : ℕ) (v p : Point) :=
  fderiv ℝ (profile d m) p v

omit [CompleteSpace E] in
theorem smooth_deriv (d : TransportDirection) (hm : 0 < (m : ℝ)) (hi : LocallyIntegrable u)
    (z v : Point) : fderiv ℝ (smooth d m u) z v = act (gradient d m v) u z := by
  let op := (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip
  have sk := profile_compact d hm
  have ck := profile_smooth d m
  change fderiv ℝ (convolution u (profile d m) op volume) z v = _
  rw [(sk.hasFDerivAt_convolution_right op hi ck z).fderiv, act_eq]
  exact convolution_precompR_apply _ hi (sk.fderiv ℝ) (ck.continuous_fderiv one_ne_zero) z v

/-- A compactly supported averaging kernel or one of its derivatives. -/
structure Tap (k : Point → ℝ) (m : ℕ) (A : ℝ) : Prop where
  continuous : Continuous k
  radius : ∀ p, k p ≠ 0 → ‖p‖ ≤ m
  int : Integrable k
  le : (∫ p, ‖k p‖) ≤ A

theorem profile_tap (d : TransportDirection) (hm : 0 < (m : ℝ)) : Tap (profile d m) m 1 := by
  refine ⟨(profile_smooth d m).continuous, ?_,
    (profile_smooth d m).continuous.integrable_of_hasCompactSupport (profile_compact d hm), ?_⟩
  · intro p hp
    have h := profile_support d hm (p := 0) (z := p) (by simpa using hp)
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg] at h
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    exact ⟨h.1.trans (half_le_self hm.le), h.2.trans (half_le_self hm.le)⟩
  · have e := profile_mass d hm 0
    rw [integral_sub_left_eq_self] at e
    simp_rw [Real.norm_of_nonneg (profile_nonneg ..), e]
    exact le_rfl

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] in
theorem Tap.product (h : Tap k m A) (mu : Measurable u) (bd : ∀ p, ‖u p‖ ≤ B) (z : Point) :
    Integrable (fun w => k w • u (z - w)) := by
  apply (h.int.norm.mul_const B).mono'
    (h.continuous.measurable.smul
      (mu.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  apply ae_of_all
  intro p
  change ‖k p • u (z - p)‖ ≤ ‖k p‖ * B
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem Tap.act_le (h : Tap k m A) (bd : ∀ p, ‖u p‖ ≤ B) (bp : 0 ≤ B) (z : Point) :
    ‖act k u z‖ ≤ A * B := by
  have v := mul_le_mul_of_nonneg_right h.le bp
  rw [← integral_mul_const] at v
  apply le_trans _ v
  apply norm_integral_le_of_norm_le (h.int.norm.mul_const B)
  apply ae_of_all
  intro p
  change ‖k p • u (z - p)‖ ≤ ‖k p‖ * B
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)

omit [CompleteSpace E] in
theorem Cost.weight {v : Point → ℝ} (h : Cost v A) (mu : Measurable u)
    (bd : ∀ p, ‖u p‖ ≤ 1) : Cost (fun p => v p • u p) A := by
  apply Cost.of_le (h.int.aestronglyMeasurable.smul mu.aestronglyMeasurable) h.int.norm _ h.le
  apply ae_of_all
  intro p
  change ‖v p • u p‖ ≤ ‖v p‖
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (bd _)

theorem Tap.exchange (h : Tap k m A) (hm : 0 < (m : ℝ))
    (move : Moves b B) (mb : Measurable b) {C : ℝ} (bb : ∀ p, ‖b p‖ ≤ C)
    (pos : 0 ≤ B) (mu : Measurable u) (bu : ∀ p, ‖u p‖ ≤ 1) :
    Cost (fun p => act k (fun z => b z • u z) p - b p • act k u p) (A * (m * B)) := by
  let F (w z : Point) := k w • ((b (z - w) - b z) • u (z - w))
  have ms : Measurable (fun x : Point × Point => x.2 - x.1) :=
    measurable_snd.sub measurable_fst
  have mf : Measurable (Function.uncurry F) :=
    (h.continuous.measurable.comp measurable_fst).smul
      (((mb.comp ms).sub (mb.comp measurable_snd)).smul (mu.comp ms))
  have each (w : Point) : Cost (F w) (‖k w‖ * (m * B)) := by
    by_cases e : k w = 0
    · simpa [F, e] using (Cost.zero (E := E))
    exact ((move m hm w (h.radius w e)).weight
      (mu.comp (measurable_id.sub measurable_const)) (fun p => bu (p-w))).scale (k w)
  have bill := Cost.average mf.aestronglyMeasurable (h.int.norm.mul_const (m * B)) each
    ((integral_mul_const ..).le.trans (mul_le_mul_of_nonneg_right h.le (by positivity)))
  apply bill.congr
  intro p
  have c : ∀ z, ‖b z • u z‖ ≤ C := fun z => by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (bu _)).trans (bb z)
  rw [act, act, ← integral_smul, ← integral_sub
    (f := fun w => k w • b (p-w) • u (p-w)) (g := fun w => b p • k w • u (p-w))
    (h.product (mb.smul mu) c p) ((h.product mu bu p).smul _)]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  simp only [F, sub_smul, smul_sub, smul_comm (b p) (k w)]

theorem Tap.apply_cost (h : Tap k m A) (mu : Measurable u) (hu : Cost u B) (pos : 0 ≤ B) :
    Cost (act k u) (A * B) := by
  let F (w z : Point) := k w • u (z - w)
  have mf : Measurable (Function.uncurry F) :=
    (h.continuous.measurable.comp measurable_fst).smul (mu.comp (measurable_snd.sub measurable_fst))
  exact Cost.average mf.aestronglyMeasurable (h.int.norm.mul_const B)
    (fun w => (hu.shift w).scale (k w))
    ((integral_mul_const ..).le.trans (mul_le_mul_of_nonneg_right h.le pos))

end Current

end Rigidity

end SquarePacking.SquareCovering
