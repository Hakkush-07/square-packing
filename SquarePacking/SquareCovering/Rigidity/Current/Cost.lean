module

public import SquarePacking.SquareCovering.Rigidity.Current.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integral bounds for errors in the plane -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

variable {E : Type} [NormedAddCommGroup E]

structure Cost (u : Point → E) (C : ℝ) : Prop where
  int : Integrable u
  le : (∫ z, ‖u z‖) ≤ C

namespace Cost

variable {A B : ℝ} {u v : Point → E}

theorem mono (h : Cost u A) (le : A ≤ B) : Cost u B := ⟨h.int, h.le.trans le⟩

theorem congr (h : Cost u A) (eq : ∀ p, u p = v p) : Cost v A :=
  (funext eq : u = v) ▸ h

theorem of_le {f : Point → ℝ} (mi : AEStronglyMeasurable u)
    (i : Integrable f) (le : ∀ᵐ p, ‖u p‖ ≤ f p) (area : (∫ z, f z) ≤ A) : Cost u A :=
  ⟨i.mono' mi le, (integral_mono_of_nonneg (ae_of_all _ fun p => norm_nonneg (u p))
    i le).trans area⟩

theorem add (hu : Cost u A) (hv : Cost v B) : Cost (fun p => u p + v p) (A+B) :=
  of_le (hu.int.aestronglyMeasurable.add hv.int.aestronglyMeasurable)
    (hu.int.norm.add hv.int.norm) (ae_of_all _ fun p => norm_add_le (u p) (v p))
    (by simp only [Pi.add_apply]; rw [integral_add hu.int.norm hv.int.norm]
        exact add_le_add hu.le hv.le)

theorem sub (hu : Cost u A) (hv : Cost v B) : Cost (fun p => u p - v p) (A+B) :=
  of_le (hu.int.aestronglyMeasurable.sub hv.int.aestronglyMeasurable)
    (hu.int.norm.add hv.int.norm) (ae_of_all _ fun p => norm_sub_le (u p) (v p))
    (by simp only [Pi.add_apply]; rw [integral_add hu.int.norm hv.int.norm]
        exact add_le_add hu.le hv.le)

theorem scale {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (h : Cost u A) (a : 𝕜) : Cost (fun p => a • u p) (‖a‖ * A) := by
  refine ⟨h.int.smul a, ?_⟩
  simp_rw [norm_smul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.le (norm_nonneg a)

theorem zero : Cost (fun _ => (0 : E)) 0 := ⟨integrable_zero .., by simp⟩

theorem shift (h : Cost u A) (w : Point) : Cost (fun p => u (p - w)) A := by
  let : (volume : Measure Point).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact ⟨h.int.comp_sub_right w,
    (integral_sub_right_eq_self (fun p => ‖u p‖) w).le.trans h.le⟩

/-- Integrating a family of errors. Each section is charged before
the outer integration, so differentiating the kernel incurs no
regularity assumption on the translated fields. -/
theorem average [NormedSpace ℝ E] [CompleteSpace E] {F : Point → Point → E}
    (mf : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume))
    {g : Point → ℝ} (i : Integrable g) (h : ∀ x, Cost (F x) (g x))
    (b : (∫ p, g p) ≤ A) : Cost (fun z => ∫ x, F x z) A := by
  have gm := mf.norm.integral_prod_right'
  have comp : (fun x => ∫ p, ‖F x p‖) ≤ᵐ[volume] g := ae_of_all _ fun x => (h x).le
  have inner : Integrable (fun x => ∫ p, ‖F x p‖) := by
    apply i.mono' gm
    filter_upwards [comp] with x hx
    change ‖∫ p, ‖F x p‖‖ ≤ g x
    rw [Real.norm_of_nonneg (integral_nonneg (fun p => norm_nonneg (F x p)))]
    exact hx
  have fi := (integrable_prod_iff mf).mpr ⟨ae_of_all _ fun x => (h x).int, inner⟩
  refine ⟨fi.integral_prod_right, ?_⟩
  have le := integral_mono_of_nonneg
    (ae_of_all volume fun z => norm_nonneg (∫ x, F x z)) fi.norm.integral_prod_right
    (ae_of_all _ fun z => norm_integral_le_integral_norm (fun x => F x z))
  exact le.trans (((integral_prod_symm _ fi.norm).symm.trans (integral_prod _ fi.norm)).le.trans
    ((integral_mono_ae inner i comp).trans b))

end Cost

end Current

end Rigidity

end SquarePacking.SquareCovering
