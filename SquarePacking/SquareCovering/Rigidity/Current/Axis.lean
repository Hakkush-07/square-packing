module

public import SquarePacking.SquareCovering.Rigidity.Current.Gradient
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Differentiating along a section, allowing finitely many cuts at the walls -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

variable {m : ℕ} {d : TransportDirection} {A B : ℝ} {k : Point → ℝ}

theorem Tap.integrable {F : Point → ℂ} (h : Tap k m A) (mf : Measurable F)
    (bd : ∀ p, ‖F p‖ ≤ B) (z : Point) :
    Integrable (fun p => k (z - p) • F p) := by
  have e := (h.product mf bd z).comp_sub_left z
  simpa only [sub_sub_cancel] using e

theorem Tap.vanish (h : Tap k m A) {x y : ℝ} (z : Point)
    (e : y ≤ z.2 - m - 1 ∨ z.2 + m + 1 ≤ y) : k (z - (x, y)) = 0 := by
  by_contra ne
  have u := h.radius _ ne
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at u
  have v : |z.2 - y| ≤ m := (max_le_iff.mp u).2
  rcases e with e | e <;> linarith only [e, (abs_le.mp v).1, (abs_le.mp v).2]

theorem axis_deriv {F D : Point → ℂ} {C : ℝ} {s : Set ℝ} (hs : s.Countable)
    (hm : 0 < (m : ℝ)) (hg : Tap (gradient d m (0, 1)) m A)
    (mf : Measurable F) (bf : ∀ p, ‖F p‖ ≤ B) (md : Measurable D) (bd : ∀ p, ‖D p‖ ≤ C)
    (cf : ∀ x, Continuous fun y => F (x, y))
    (df : ∀ x y, y ∉ s → HasDerivAt (fun u => F (x, u)) (D (x, y)) y) (z : Point) :
    act (gradient d m (0, 1)) F z = act (profile d m) D z := by
  let g := gradient d m (0, 1)
  let k := profile d m
  let R (p : Point) := g (z - p) • F p - k (z - p) • D p
  have hk := profile_tap d hm
  have i := hg.integrable mf bf z
  have j := hk.integrable md bd z
  have ri : Integrable R (volume.prod volume) := i.sub j
  rw [← sub_eq_zero, act_eq, act_eq, ← integral_sub i j]
  change (∫ p, R p) = 0
  rw [Measure.volume_eq_prod, integral_prod _ ri]
  apply integral_eq_zero_of_ae
  filter_upwards [ri.prod_right_ae] with x rx
  let a := z.2 - m - 1
  let b := z.2 + m + 1
  have le : a ≤ b := by unfold a b; linarith
  let U (y : ℝ) := k (z - (x, y)) • F (x, y)
  have edge (y : ℝ) (hy : y ≤ a ∨ b ≤ y) : U y = 0 := by
    simp only [U, k, hk.vanish z hy, zero_smul]
  have support (y : ℝ) (hy : y ∉ Ioc a b) : R (x, y) = 0 := by
    have off : y ≤ a ∨ b ≤ y := by
      by_contra! v
      exact hy ⟨v.1, v.2.le⟩
    simp only [R, k, g, hk.vanish z off, hg.vanish z off, zero_smul, sub_self]
  have du (y : ℝ) (hy : y ∈ Ioo a b \ s) : HasDerivAt (fun t => -U t) (R (x, y)) y := by
    have dx : HasDerivAt (fun t => z - (x, t)) (-(0, 1) : Point) y :=
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)).const_sub z
    have dk : HasDerivAt (fun t => k (z - (x, t))) (-g (z - (x, y))) y := by
      have h := (profile_smooth d m).differentiable one_ne_zero
      have q := (h _).hasFDerivAt.comp_hasDerivAt y dx
      rw [map_neg] at q
      exact q
    convert (dk.smul (df x y hy.2)).neg using 1
    simp [R, neg_smul, sub_eq_add_neg, add_comm]
  have ct : Continuous (fun y => -U y) :=
    ((hk.continuous.comp (continuous_const.sub (continuous_const.prodMk continuous_id))).smul
      (cf x)).neg
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero support,
    ← intervalIntegral.integral_of_le le,
    integral_eq_of_hasDerivAt_off_countable_of_le _ _ le hs ct.continuousOn du
      rx.intervalIntegrable, edge b (Or.inr le_rfl), edge a (Or.inl le_rfl)]
  simp

end Current

end Rigidity

end SquarePacking.SquareCovering
