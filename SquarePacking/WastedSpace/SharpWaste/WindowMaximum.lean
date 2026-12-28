module

public import SquarePacking.WastedSpace.SharpWaste.WindowVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From an integral at the anchor to a pointwise bound

First transfer the absolute integral using the positive Jacobian.
On the target section take an actual unit interval containing the
point, including when the point is on a wall.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {t₀ : ℝ}

theorem material_integral (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    (speed : ∀ p, ‖v p‖ ≤ 1) {f w : Point → ℝ}
    (cf : ContDiff ℝ 1 f) (cw : Continuous w) (nw : ∀ p, 0 ≤ w p)
    (cap : ∀ p, |f p| ≤ 1)
    (grad : ∀ p, ‖fderiv ℝ f p‖ + |transverseDerivative v p| ≤ w p)
    {t l r : ℝ} (anchor : t₀ ∈ Icc l r) (ht : t ∈ Icc l r) (a b : ℝ) :
    (∫ x in Icc (F.position t a) (F.position t b), |f (x, t)|) ≤
      (∫ x in Icc a b, |f (x, t₀)|) + Restart.swept F w a b l r := by
  obtain ⟨ii, mass⟩ := label_mass F hv cw a b (anchor.1.trans anchor.2)
  have ci (s : ℝ) : Continuous (fun x => |f (x, s)|) :=
    (cf.continuous.comp (continuous_id'.prodMk continuous_const)).abs
  have ix : IntegrableOn (fun x => |f (x, t)|) (F.position t '' Icc a b) := by
    rw [section_image]
    exact (ci t).integrableOn_Icc
  rw [← section_image F, ← mass, ← integral_add (ci t₀).integrableOn_Icc ii]
  apply image_integral_loss F hv t measurableSet_Icc ix ((ci t₀).integrableOn_Icc.add ii)
  intro y _
  change F.jacobian t y * |f (F.position t y, t)| ≤ |f (y, t₀)| + _
  have step := (abs_sub_abs_le_abs_sub ..).trans
    (material_variation F hv speed cf cw nw cap grad anchor ht y)
  rw [abs_mul, abs_of_pos (F.jacobian_pos _ _)] at step
  linarith

theorem unit_maximum {f : Point → ℝ} (cf : ContDiff ℝ 1 f) {a b t C : ℝ}
    (wide : a + 1 ≤ b) (grad : ∀ x ∈ Icc a b, |transverseDerivative f (x, t)| ≤ C)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |f (x, t)| ≤ (∫ y in Icc a b, |f (y, t)|) + 2 * C := by
  let u := max a (x - 1)
  let J := Icc u (u + 1)
  have sub : J ⊆ Icc a b := Icc_subset_Icc (le_max_left ..)
    (by rw [← le_sub_iff_add_le]; exact max_le (by linarith) (by linarith [hx.2]))
  have xj : x ∈ J :=
    ⟨max_le hx.1 (by linarith), by linarith [show x - 1 ≤ u from le_max_right ..]⟩
  have len : volume.real J = 1 := by simp [J, Real.volume_real_Icc]
  have ct : Continuous (fun y => |transverseDerivative f (y, t)|) :=
    ((continuous_transverseDerivative cf).comp (continuous_id'.prodMk continuous_const)).abs
  have ci : Continuous (fun y => |f (y, t)|) :=
    (cf.continuous.comp (continuous_id'.prodMk continuous_const)).abs
  have le (y) (hy : y ∈ J) : |f (y, t) - f (u, t)| ≤ C := by
    apply (section_variation cf t hy).trans
    apply (setIntegral_mono_on ct.integrableOn_Icc
      (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      (fun p hp => grad p (sub hp))).trans_eq
    rw [setIntegral_const, len, one_smul]
  have bound : |f (x, t)| - 2 * C ≤ ∫ y in J, |f (y, t)| := by
    calc
      _ = ∫ _ in J, |f (x, t)| - 2 * C := by rw [setIntegral_const, len, one_smul]
      _ ≤ _ := by
        apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
          ci.integrableOn_Icc measurableSet_Icc
        intro y hy
        have h := le y hy
        rw [abs_sub_comm] at h
        linarith [le x xj, abs_sub_le (f (x, t)) (f (u, t)) (f (y, t)),
          abs_sub_abs_le_abs_sub (f (x, t)) (f (y, t))]
  exact sub_le_iff_le_add.mp (bound.trans
    (setIntegral_mono_set ci.integrableOn_Icc (ae_of_all _ fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall sub)))

theorem swept_multiple (F : TransverseFlow v t₀) (w : Point → ℝ) (C a b l r : ℝ) :
    Restart.swept F (fun p => C * w p) a b l r = C * Restart.swept F w a b l r := by
  simp only [Restart.swept, integral_const_mul, intervalIntegral.integral_const_mul]

end SquarePacking.WastedSpace.SharpWaste
