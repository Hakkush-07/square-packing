module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Aperture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Opposite tests built from a single signed column

Linear ramps suffice. They have disjoint supports and a common
integrable bound for their variation. A small variation on the
travel interval puts the whole interval on a plateau.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open scoped Interval

structure Mask (ψ g : ℝ → ℝ) : Prop extends Cut ψ where
  slope : Integrable g
  nn : ∀ t, 0 ≤ g t
  move : ∀ {x y u v : ℝ}, x ∈ uIcc u v → y ∈ uIcc u v →
    |ψ x - ψ y| ≤ ∫ t in uIcc u v, g t

def ramp (x : ℝ) := min 1 (max x 0)

theorem ramp_range (x : ℝ) : ramp x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_right ..),min_le_left ..⟩

theorem ramp_mono : Monotone ramp := fun _ _ h => min_le_min le_rfl (max_le_max h le_rfl)

theorem ramp_step (x y : ℝ) : |ramp x - ramp y| ≤ |x - y| := by
  apply (abs_min_sub_min_le_max ..).trans
  exact max_le (by rw [sub_self,abs_zero]; exact abs_nonneg _) (abs_max_sub_max_le_abs ..)

def mask (η : ℝ) (f : ℝ → ℝ) (t : ℝ) := ramp ((f t - η / 2) / (η / 4))

variable {f g : ℝ → ℝ} {η : ℝ}

theorem masks_disjoint (p : 0 < η) (f : ℝ → ℝ) (t : ℝ) :
    mask η f t + mask η (-f) t ≤ 1 := by
  have z (x : ℝ) (h : x ≤ 0) : ramp ((x - η / 2) / (η / 4)) = 0 := by
    rw [ramp,max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
      min_eq_right zero_le_one]
  unfold mask
  rcases le_total (f t) 0 with neg | pos
  · rw [z _ neg,zero_add]
    exact (ramp_range _).2
  rw [Pi.neg_apply,z _ (neg_nonpos.mpr pos),add_zero]
  exact (ramp_range _).2

theorem mask_plateau (p : 0 < η) {x t : ℝ} (a : η ≤ f x)
    (small : |f t - f x| ≤ η / 4) : mask η f t = 1 := by
  apply min_eq_left
  apply le_trans _ (le_max_left ..)
  exact (le_div_iff₀ (by positivity)).mpr (by linarith [(abs_le.mp small).1])

theorem mask_of_rate (p : 0 < η) (cf : Continuous f) (ig : Integrable g)
    (ng : ∀ t, 0 ≤ g t)
    (step : ∀ x y, |f x - f y| ≤ ∫ t in uIcc x y, g t) :
    Mask (mask η f) (fun t => (4 / η) * g t) := by
  refine ⟨⟨by unfold mask ramp; fun_prop,fun _ => ramp_range _⟩,
    ig.const_mul _,fun _ => mul_nonneg (by positivity) (ng _),?_⟩
  intro x y u v hx hy
  apply (ramp_step ..).trans
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (by positivity : 0 < η / 4),
    integral_const_mul,show |f x - f y| / (η / 4) = (4 / η) * |f x - f y| by field_simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (step x y).trans (setIntegral_mono_set ig.integrableOn (ae_of_all _ ng)
    (Filter.Eventually.of_forall (Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2))))

theorem opposite_masks (p : 0 < η) (cf : Continuous f) (ig : Integrable g)
    (ng : ∀ t, 0 ≤ g t)
    (step : ∀ x y, |f x - f y| ≤ ∫ t in uIcc x y, g t) :
    Mask (mask η f) (fun t => (4 / η) * g t) ∧
    Mask (mask η (-f)) (fun t => (4 / η) * g t) ∧
    ∀ t, mask η f t + mask η (-f) t ≤ 1 := by
  refine ⟨mask_of_rate p cf ig ng step,mask_of_rate p cf.neg ig ng ?_,masks_disjoint p f⟩
  intro x y
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact step x y

end SquarePacking.WastedSpace.SharpWaste.Spans
