module

public import SquarePacking.SquareCovering.Rigidity.Section
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Convolution preserves the transverse integral of the angle bound -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Control

variable {n m : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f : Point → ℝ}

def transverse (d : TransportDirection) (p : Point) := (d.physical.symm p).1

private theorem majorant (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (d : TransportDirection) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Integrable g ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x) = ∫ p, f p ∧
      ∀ᵐ p : Point, ∀ i, p ∈ owned t L i → (t i).inclination ≤ g (transverse d p) := by
  let a := match d with
    | .vertical => col f
    | .horizontal => row f
  have prop : (Integrable a ∧ (∫ x, a x) = ∫ p, f p) ∧
      (∀ x, 0 ≤ a x) ∧ (∀ᵐ p : Point, ∀ i, p ∈ owned t L i →
        (t i).inclination ≤ a (transverse d p)) := by
    cases d with
    | vertical =>
      refine ⟨h.cols, h.col_nonneg, ?_⟩
      filter_upwards [h.projections hl c] with p hp i e
      exact (hp i (owned_subset t L i e).2).1
    | horizontal =>
      refine ⟨h.rows, h.row_nonneg, ?_⟩
      filter_upwards [h.projections hl c] with p hp i e
      exact (hp i (owned_subset t L i e).2).2
  obtain ⟨⟨i, eq⟩, nn, proj⟩ := prop
  let g := fun x => max (i.aestronglyMeasurable.mk a x) 0
  have same : a =ᵐ[volume] g := by
    filter_upwards [i.aestronglyMeasurable.ae_eq_mk] with x e
    simp only [g, ← e, max_eq_left (nn x)]
  refine ⟨g, i.aestronglyMeasurable.measurable_mk.max measurable_const,
    i.congr same, fun x => le_max_right .., (integral_congr_ae same).symm.trans eq, ?_⟩
  have ae : ∀ᵐ p : Point, a (transverse d p) = g (transverse d p) := by
    cases d
    · exact Measure.quasiMeasurePreserving_fst.ae same
    · exact Measure.quasiMeasurePreserving_snd.ae same
  filter_upwards [ae, proj] with p e hp i hi
  exact (hp i hi).trans_eq e

local instance : (volume : Measure Point).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- A projection controls a whole line of windows. Translating the
integration variable before applying Fubini saves a factor of the radius. -/
theorem averaged_projection (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (d : TransportDirection) (hm : 0 < (m : ℝ)) (y : ℝ) :
    ∃ b : ℝ → ℝ, Integrable b ∧ (∀ x, 0 ≤ b x) ∧ (∫ x, b x) = ∫ p, f p ∧
      ∀ᵐ x : ℝ, ∑ i, (t i).inclination *
        (∫ p in owned t L i, kernel m (d.physical (x, y)) p) ≤ b x := by
  obtain ⟨g, mg, ig, nn, eq, proj⟩ := majorant h hl c d
  let W (p : Point) (x : ℝ) := kernel m 0 p * g (transverse d p + x)
  have mw : Measurable (Function.uncurry W) := by
    have k : Continuous (kernel m 0) := by
      have e := (kernel_continuous m).comp
        (show Continuous (fun p : Point => ((0 : Point), p)) by fun_prop)
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using e
    have a : Continuous (transverse d) := continuous_fst.comp d.physical.symm.continuous
    unfold Function.uncurry W
    exact (k.measurable.comp measurable_fst).mul
      (mg.comp ((a.measurable.comp measurable_fst).add measurable_snd))
  have pos (p : Point) (x : ℝ) : 0 ≤ W p x := mul_nonneg (kernel_nonneg ..) (nn _)
  have area (p : Point) : (∫ x, W p x) = kernel m 0 p * ∫ p, f p := by
    simp only [W, integral_const_mul, integral_add_left_eq_self, eq]
  have iw : Integrable (Function.uncurry W) (volume.prod volume) := by
    apply (integrable_prod_iff mw.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun p => (ig.comp_add_left (transverse d p)).const_mul (kernel m 0 p), ?_⟩
    change Integrable (fun p => ∫ x, ‖W p x‖)
    simp_rw [Real.norm_of_nonneg (pos _ _), area]
    exact (kernel_integrable hm 0).mul_const _
  refine ⟨fun x => ∫ p, W p x, iw.integral_prod_right,
    fun x => integral_nonneg fun p => pos p x, ?_, ?_⟩
  · have e := (integral_prod_symm _ iw).symm.trans (integral_prod _ iw)
    simp only [Function.uncurry_apply_pair, area, integral_mul_const,
      kernel_mass hm 0, one_mul] at e
    exact e
  filter_upwards [iw.prod_left_ae] with x hx
  let z := d.physical (x, y)
  let F (p : Point) := kernel m z p * g (transverse d p)
  have shift (p : Point) : F p = W (p - z) x := by
    have e : transverse d (p - z) + x = transverse d p := by
      simp [transverse, z]
    simp only [W, F, e, kernel, sub_zero]
  have fi : Integrable F := by
    rw [funext shift]
    change Integrable (fun p => W p x) at hx
    exact hx.comp_sub_right z
  have same : (∫ p, F p) = ∫ p, W p x := by
    simp_rw [shift]
    exact integral_sub_right_eq_self (fun p => W p x) z
  rw [← same]
  apply le_trans _ (setIntegral_le_integral (s := rect L L) fi
    (ae_of_all _ fun p => mul_nonneg (kernel_nonneg ..) (nn _)))
  rw [← c.integral_owned (fun _ => fi.integrableOn)]
  apply Finset.sum_le_sum
  intro i _
  rw [← integral_const_mul]
  apply integral_mono_ae ((kernel_integrable hm z).integrableOn.const_mul _) fi.integrableOn
  filter_upwards [ae_restrict_of_ae proj, ae_restrict_mem (measurable_owned t L i)] with p hp hi
  exact (mul_le_mul_of_nonneg_right (hp i hi) (kernel_nonneg m z p)).trans_eq (mul_comm ..)

end Rigidity

end SquarePacking.SquareCovering
