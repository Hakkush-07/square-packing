module

public import SquarePacking.WastedSpace.SharpWaste.Charging.PackingPatches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging a whole section of local disks to one window

A unit of transverse margin keeps the entire interval inside
the moving walls for a unit of time, in either orientation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

open scoped NNReal

theorem reflected_integral {f : ℝ → ℝ} (cf : Continuous f) (nf : ∀ x, 0 ≤ f x)
    {u v a b s : ℝ} (sign : |s| = 1) (sub : ∀ x ∈ Icc u v, s * x ∈ Icc a b) :
    (∫ x in Icc u v, f (s * x)) ≤ ∫ x in Icc a b, f x := by
  have mono {x y : ℝ} (inc : Icc x y ⊆ Icc a b) :
      (∫ z in Icc x y, f z) ≤ ∫ z in Icc a b, f z :=
    setIntegral_mono_set cf.integrableOn_Icc (ae_of_all _ nf) (Filter.Eventually.of_forall inc)
  rcases eq_or_eq_neg_of_abs_eq sign with rfl | rfl
  · simp only [one_mul] at sub ⊢
    exact mono (fun _ h => sub _ h)
  simp only [neg_one_mul] at sub ⊢
  by_cases h : u ≤ v
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_neg, intervalIntegral.integral_of_le (neg_le_neg h),
      ← integral_Icc_eq_integral_Ioc]
    apply mono
    intro x hx
    simpa only [neg_neg] using sub (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [Icc_eq_empty_of_lt (lt_of_not_ge h), setIntegral_empty]
  exact integral_nonneg nf

theorem buffer_integral {v : Point → ℝ} {t₀ : ℝ} (F : TransverseFlow v t₀)
    (speed : ∀ p, ‖v p‖ ≤ 1) {ι : Type*} (tile : ι → UnitSquare) (d : TransportDirection)
    {a b l r t : ℝ} (ab : a ≤ b) (lt : l ≤ t) (tr : t + 1 ≤ r) :
    (∫ x in Icc (F.position t a + 1) (F.position t b - 1), buffer tile (d.physical (x, t))) ≤
      Restart.swept F (windowDensity tile ∘ d.physical) a b l r := by
  let w := windowDensity tile ∘ d.physical
  let J := Icc (F.position t a + 1) (F.position t b - 1)
  let g := fun u => ∫ x in Icc (F.position u a) (F.position u b), w (x, u)
  let f := fun x : ℝ => buffer tile (d.physical (x, t))
  have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
  have cg : Continuous g := continuous_swept F cw ab
  have cf : Continuous f := (buffer_continuous tile).comp
    (d.physical.continuous.comp (continuous_id'.prodMk continuous_const))
  have step (u : ℝ) (hu : u ∈ Icc t (t + 1)) : (∫ x in J, f x) ≤ g u := by
    have dt : dist u t ≤ 1 := by rw [Real.dist_eq, abs_le]; constructor <;> linarith [hu.1, hu.2]
    have shift (c) : |F.position u c - F.position t c| ≤ 1 := by
      have lip := (F.lipschitz_trajectory (L := 1) (by simpa using speed) c).dist_le_mul u t
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at lip
      exact lip.trans dt
    have cs : Continuous (fun x : ℝ => w (x, u)) :=
      cw.comp (continuous_id'.prodMk continuous_const)
    have high (x : ℝ) : f x ≤ w (x, u) := by
      have near : dist (d.physical (x, t)) (d.physical (x, u)) ≤ 5 := by
        rw [d.physical.dist_map, Prod.dist_eq, dist_self, dist_comm t u]
        exact max_le (by norm_num) (by linarith)
      exact ENNReal.toReal_mono (localWaste_ne_top _ 200 _)
        (measure_mono (inter_subset_inter (shift_disk near).2.1 Subset.rfl))
    apply (integral_mono (μ := volume.restrict J) cf.integrableOn_Icc
      cs.integrableOn_Icc high).trans
    apply setIntegral_mono_set cs.integrableOn_Icc (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    exact Filter.Eventually.of_forall (fun x hx =>
      ⟨by linarith [hx.1, abs_le.mp (shift a)], by linarith [hx.2, abs_le.mp (shift b)]⟩)
  have avg := setIntegral_mono_on (μ := volume)
    (integrableOn_const (C := ∫ x in J, f x) measure_Icc_lt_top.ne)
    cg.integrableOn_Icc measurableSet_Icc step
  rw [setIntegral_const, Real.volume_real_Icc, add_sub_cancel_left, max_eq_left zero_le_one,
    one_smul] at avg
  rw [Restart.swept, intervalIntegral.integral_of_le (by linarith : l ≤ r),
    ← integral_Icc_eq_integral_Ioc]
  exact avg.trans (setIntegral_mono_set cg.integrableOn_Icc
    (ae_of_all _ fun _ => integral_nonneg fun _ => ENNReal.toReal_nonneg)
    (Filter.Eventually.of_forall (Icc_subset_Icc lt tr)))

end SquarePacking.WastedSpace.SharpWaste.Charging
