module

public import SquarePacking.SquareCovering.Rigidity.Current.Wall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The axial derivative of a cut-off background wave -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

open Fourier

variable {d : TransportDirection} {m : ℕ} {A B C : ℝ} {b k : Point → ℝ}

theorem Moves.change (hm : 0 < (m : ℝ)) (hb : Moves b B) (pos : 0 ≤ B)
    (mb : Measurable b) (bb : ∀ p, ‖b p‖ ≤ C) (d : TransportDirection) :
    Cost (fun p => smooth d m b p - b p) (m * B) := by
  have e := (profile_tap d hm).exchange hm hb mb bb pos (u := fun _ => (1 : ℝ))
    measurable_const (fun _ => (norm_one : ‖(1 : ℝ)‖ = 1).le)
  rw [one_mul] at e
  apply e.congr
  intro p
  simp only [smul_eq_mul, mul_one, ← smooth_eq,
    smooth_constant d hm (u := fun _ => (1 : ℝ)) (a := 1) (fun _ _ => rfl)]

theorem Moves.grad {v : Point} (hm : 0 < (m : ℝ)) (hb : Moves b B) (pos : 0 ≤ B)
    (mb : Measurable b) (bb : ∀ p, ‖b p‖ ≤ C) (hg : Tap (gradient d m v) m A) :
    Cost (fun p => fderiv ℝ (smooth d m b) p v) (A * (m * B)) := by
  have e := hg.exchange hm hb mb bb pos (u := fun _ => (1 : ℝ))
    measurable_const (fun _ => (norm_one : ‖(1 : ℝ)‖ = 1).le)
  apply e.congr
  intro p
  simp only [gradient_const d hm, smul_eq_mul, mul_one, mul_zero, sub_zero,
    smooth_deriv d hm (local_of_bound mb bb)]

def modulate (b : Point → ℝ) (p : Point) := b p • wave p

theorem mod_meas (mb : Measurable b) : Measurable (modulate b) :=
  mb.smul wave_continuous.measurable

theorem mod_norm (b : Point → ℝ) (p : Point) : ‖modulate b p‖ = ‖b p‖ := by
  rw [modulate, norm_smul, wave_norm, mul_one]

theorem mod_cost (h : Cost b A) : Cost (modulate b) A :=
  h.weight wave_continuous.measurable (fun p => (wave_norm p).le)

theorem Cost.mul (a : ℂ) {F : Point → ℂ} (h : Cost F A) : Cost (fun p => a * F p) (‖a‖ * A) :=
  h.scale a

theorem act_sub (h : Tap k m A) {F G : Point → ℂ} (mf : Measurable F) (mg : Measurable G)
    (bf : ∀ p, ‖F p‖ ≤ B) (bg : ∀ p, ‖G p‖ ≤ C) (z : Point) :
    act k (fun p => F p - G p) z = act k F z - act k G z := by
  simp only [act, smul_sub, integral_sub (h.product mf bf z) (h.product mg bg z)]

private theorem wave_product (hm : 0 < (m : ℝ)) (hg : Tap (gradient d m (0, 1)) m A)
    (h : ContDiff ℝ 1 b) (bb : ∀ p, ‖b p‖ ≤ 1)
    (db : ∀ p, ‖fderiv ℝ b p (0, 1)‖ ≤ C) (z : Point) :
    act (gradient d m (0, 1)) (modulate b) z - frequency 1 * act (profile d m) (modulate b) z =
      act (profile d m) (modulate (fun p => fderiv ℝ b p (0, 1))) z := by
  let a (p : Point) := fderiv ℝ b p (0, 1)
  let D (p : Point) := modulate a p + frequency 1 * modulate b p
  have ca : Continuous a := (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cb : Continuous (modulate b) := h.continuous.smul wave_continuous
  have c₁ : Continuous (modulate a) := ca.smul wave_continuous
  have c₂ : Continuous (fun p => frequency 1 * modulate b p) := continuous_const.mul cb
  have ct : Continuous D := c₁.add c₂
  have ba : ∀ p, ‖modulate a p‖ ≤ C := fun p => (mod_norm ..).le.trans (db p)
  have b₁ : ∀ p, ‖modulate b p‖ ≤ 1 := fun p => (mod_norm ..).le.trans (bb p)
  have b₂ (p : Point) : ‖frequency 1 * modulate b p‖ ≤ ‖frequency 1‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (b₁ p)
  have dx (x y : ℝ) (_ : y ∉ (∅ : Set ℝ)) :
      HasDerivAt (fun u => modulate b (x, u)) (D (x, y)) y := by
    have v : HasDerivAt (fun u => b (x, u)) (a (x, y)) y :=
      (h.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    convert v.smul (wave_deriv x y) using 1
    · rfl
    simp only [D, modulate, Complex.real_smul]
    ring
  have hk := profile_tap d hm
  have le (p : Point) : ‖D p‖ ≤ C + ‖frequency 1‖ :=
    (norm_add_le ..).trans (add_le_add (ba p) (b₂ p))
  rw [axis_deriv countable_empty hm hg cb.measurable b₁ ct.measurable le
    (fun x => cb.comp (continuous_const.prodMk continuous_id)) dx,
    ← act_mul, sub_eq_iff_eq_add]
  simp only [act, D, smul_add, integral_add (hk.product c₁.measurable ba z)
    (hk.product c₂.measurable b₂ z), a]

theorem cutoff_error (hm : 0 < (m : ℝ)) (hg : Tap (gradient d m (0, 1)) m A)
    (h₁ : Tap (gradient d 1 (0, 1)) 1 B)
    (hb : Moves b C) (pos : 0 ≤ C) (mb : Measurable b) (bb : ∀ p, ‖b p‖ ≤ 1) :
    Cost (fun z => act (gradient d m (0, 1)) (modulate b) z -
      frequency 1 * act (profile d m) (modulate b) z) (B * C + (A + ‖frequency 1‖) * C) := by
  have hp : 0 < ((1 : ℕ) : ℝ) := by norm_num
  let u := smooth d 1 b
  let a (p : Point) := fderiv ℝ u p (0, 1)
  have cu : ContDiff ℝ 1 u := smooth_regular d hp (local_of_bound mb bb)
  have bu (p : Point) : ‖u p‖ ≤ 1 := smooth_le d hp bb p
  have ca : Continuous a := (cu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ba (p : Point) : ‖a p‖ ≤ B := by
    unfold a u
    rw [smooth_deriv d hp (local_of_bound mb bb)]
    exact (h₁.act_le bb zero_le_one p).trans_eq (mul_one _)
  have ua : Cost a (B * C) := by simpa [a, u] using hb.grad hp pos mb bb h₁
  have diff : Cost (fun p => u p - b p) C := by simpa [u] using hb.change hp pos mb bb d
  have delta : Cost (fun p => modulate u p - modulate b p) C :=
    (mod_cost diff).congr fun p => sub_smul ..
  have md : Measurable (fun p => modulate u p - modulate b p) :=
    (mod_meas cu.continuous.measurable).sub (mod_meas mb)
  have nn : 0 ≤ B * C := (integral_nonneg fun _ => norm_nonneg _).trans ua.le
  have hk := profile_tap d hm
  have small := hk.apply_cost (mod_meas ca.measurable) (mod_cost ua) nn
  have bill := small.sub ((hg.apply_cost md delta pos).sub
    ((hk.apply_cost md delta pos).mul (frequency 1)))
  apply (bill.mono (by linarith only)).congr
  intro p
  have ub (q : Point) : ‖modulate u q‖ ≤ 1 := (mod_norm ..).le.trans (bu q)
  have ob (q : Point) : ‖modulate b q‖ ≤ 1 := (mod_norm ..).le.trans (bb q)
  rw [← wave_product hm hg cu bu ba, act_sub hg (mod_meas cu.continuous.measurable)
    (mod_meas mb) ub ob, act_sub hk (mod_meas cu.continuous.measurable) (mod_meas mb) ub ob]
  ring

end Current

end Rigidity

end SquarePacking.SquareCovering
