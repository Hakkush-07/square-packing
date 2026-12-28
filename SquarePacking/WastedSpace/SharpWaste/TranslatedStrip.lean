module

public import SquarePacking.WastedSpace.SharpWaste.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation on the strip translated with a wall

The samples travel at the speed of the left wall. Integrating
their derivatives in the offset gives the physical slab cost
with no Jacobian or derivative of the weight.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v f g : Point → ℝ} {s l r a b d M : ℝ} {w : ℝ → ℝ}

theorem translated_path (F : TransverseFlow v s) (hv : Continuous v)
    (speed : ∀ p, ‖v p‖ ≤ 1) (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (grad : ∀ p, ‖fderiv ℝ f p‖ ≤ g p) (a x : ℝ)
    {t u : ℝ} (ht : t ∈ Icc l r) (hu : u ∈ Icc l r) :
    |f (F.position t a + x, t) - f (F.position u a + x, u)| ≤
      ∫ y in Icc l r, g (F.position y a + x, y) := by
  let p := fun y => (F.position y a + x, y)
  let V := fun y => (v (F.position y a, y), (1 : ℝ))
  let h := fun y => fderiv ℝ f (p y) (V y)
  have cp : Continuous p := ((F.continuous_trajectory a).add continuous_const).prodMk continuous_id'
  have cv : Continuous V :=
    (hv.comp ((F.continuous_trajectory a).prodMk continuous_id')).prodMk continuous_const
  have ch : Continuous h := ((hf.continuous_fderiv one_ne_zero).comp cp).clm_apply cv
  have der (y) : HasDerivAt (fun y => f (p y)) (h y) y := by
    have dp : HasDerivAt p (V y) y :=
      ((F.velocity y a).add_const x).prodMk (hasDerivAt_id' y)
    exact (hf.differentiable_one (p y)).hasFDerivAt.comp_hasDerivAt y dp
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => der y)
    (ch.intervalIntegrable (μ := volume) u t)
  change |f (p t) - f (p u)| ≤ _
  rw [← eq, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  have sub : uIoc u t ⊆ Icc l r :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc (le_min hu.1 ht.1) (max_le hu.2 ht.2))
  refine (setIntegral_mono_set ch.norm.integrableOn_Icc
    (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall sub)).trans ?_
  apply integral_mono ch.norm.integrableOn_Icc (hg.comp cp).integrableOn_Icc
  intro y
  have n : ‖V y‖ = 1 := by unfold V; rw [Prod.norm_mk, norm_one, max_eq_right (speed _)]
  exact ((fderiv ℝ f (p y)).le_opNorm (V y)).trans (by rw [n, mul_one]; exact grad _)

theorem translated_strip (F : TransverseFlow v s) (hg : Continuous g) (ng : ∀ p, 0 ≤ g p)
    (ab : a ≤ b) (lr : l ≤ r) (room : ∀ y ∈ Icc l r, F.position y a + d ≤ F.position y b) :
    let H := fun x => ∫ y in Icc l r, g (F.position y a + x, y)
    IntegrableOn H (Icc 0 d) ∧ (∫ x in Icc 0 d, H x) ≤ Restart.swept F g a b l r := by
  let h := fun p : Point => g (F.position p.1 a + p.2, p.1)
  have ch : Continuous h := hg.comp (((F.continuous_trajectory a).comp continuous_fst).add
    continuous_snd |>.prodMk continuous_fst)
  have ii : Integrable h ((volume.restrict (Icc l r)).prod (volume.restrict (Icc 0 d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ch.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  intro H
  refine ⟨ii.integral_prod_right, ?_⟩
  unfold H Restart.swept
  rw [← integral_prod_symm h ii, integral_prod h ii, intervalIntegral.integral_of_le lr,
    ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_mono_on ii.integral_prod_left
    (continuous_swept F hg ab).integrableOn_Icc measurableSet_Icc
  intro y hy
  let z := F.position y a
  have eq : (fun x => z + x) ⁻¹' Icc z (z + d) = Icc 0 d := by
    ext x
    simp
  have lift := (measurePreserving_add_left volume z).setIntegral_preimage_emb
    (Homeomorph.addLeft z).measurableEmbedding (fun x => g (x, y)) (Icc z (z + d))
  rw [eq] at lift
  exact lift.trans_le (setIntegral_mono_set
    (hg.comp (continuous_id'.prodMk continuous_const)).integrableOn_Icc
    (ae_of_all _ fun _ => ng _) (Filter.Eventually.of_forall (Icc_subset_Icc le_rfl (room y hy))))

def wallMean (F : TransverseFlow v s) (a : ℝ) (w : ℝ → ℝ) (d M : ℝ) (f : Point → ℝ)
    (t : ℝ) := weightedMean w d M (fun x => f (F.position t a + x, t))

theorem wall_mean_change (F : TransverseFlow v s) (hv : Continuous v)
    (speed : ∀ p, ‖v p‖ ≤ 1) (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (grad : ∀ p, ‖fderiv ℝ f p‖ ≤ g p)
    (hw : SectionWeight w d M) (ab : a ≤ b)
    (room : ∀ y ∈ Icc l r, F.position y a + d ≤ F.position y b)
    {t u : ℝ} (ht : t ∈ Icc l r) (hu : u ∈ Icc l r) :
    |wallMean F a w d M f t - wallMean F a w d M f u| ≤ Restart.swept F g a b l r / M := by
  have nn (p) := (norm_nonneg _).trans (grad p)
  obtain ⟨ii, hi⟩ := translated_strip F hg nn ab (ht.1.trans ht.2) room
  have ci (y) : Continuous (fun x => w x * f (F.position y a + x, y)) :=
    hw.cont.mul (hf.continuous.comp
      ((continuous_const.add continuous_id').prodMk continuous_const))
  unfold wallMean weightedMean
  rw [← sub_div, abs_div, abs_of_pos hw.pos, ← integral_sub (ci t).integrableOn_Icc
    (ci u).integrableOn_Icc]
  refine div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans
    (le_trans ?_ hi)) hw.pos.le
  apply setIntegral_mono_on ((ci t).sub (ci u)).abs.integrableOn_Icc ii measurableSet_Icc
  intro x hx
  simp only [Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg (hw.bound x hx).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw.bound x hx).2).trans
    (translated_path F hv speed hf hg grad a x ht hu)

end SquarePacking.WastedSpace.SharpWaste
