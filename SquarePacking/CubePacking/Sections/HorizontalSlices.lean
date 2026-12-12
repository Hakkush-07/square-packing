module

public import SquarePacking.CubePacking.Sections.Caps
import Mathlib.MeasureTheory.Measure.Prod

/-! # Volumes of horizontal slabs by their planar sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.CubePacking

/-- Tonelli's theorem in the physical coordinates used for a packing. -/
theorem volume_eq_lintegral_slice {S : Set Point3} (hS : MeasurableSet S) :
    volume S = ∫⁻ z : ℝ, volume (atHeight z ⁻¹' S) := by
  let f (p : ℝ × SquarePacking.Point) := atHeight p.1 p.2
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let g := Prod.map (id : ℝ → ℝ) (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have he : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm e
  have hg : MeasurePreserving g volume volume :=
    (MeasurePreserving.id volume).prod ((volume_preserving_finTwoArrow ℝ).symm _)
  have hf : f = e.symm ∘ g := by
    funext p
    apply e.injective
    rw [Function.comp_apply, e.apply_symm_apply]
    apply Prod.ext
    · rfl
    · funext j
      fin_cases j <;> rfl
  have hm : MeasurePreserving f volume volume := hf ▸ he.comp hg
  rw [← hm.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (hS.preimage hm.measurable)]
  rfl

namespace UnitCube

theorem section_finite (q : UnitCube) (z : ℝ) : volume (q.sectionAt z) ≠ ∞ := by
  let R := max (|q.center 0| + 1) (|q.center 1| + 1)
  have hsub : q.sectionAt z ⊆ Icc (-R,-R) (R,R) := by
    intro p hp
    have h₀ : |p.1 - q.center 0| ≤ 1 := (q.abs_coord_sub_lt_one hp 0).le
    have h₁ : |p.2 - q.center 1| ≤ 1 := (q.abs_coord_sub_lt_one hp 1).le
    have hr₀ := le_max_left (|q.center 0| + 1) (|q.center 1| + 1)
    have hr₁ := le_max_right (|q.center 0| + 1) (|q.center 1| + 1)
    dsimp [R]
    exact ⟨⟨by linarith [(abs_le.mp h₀).1, neg_abs_le (q.center 0)],
      by linarith [(abs_le.mp h₁).1, neg_abs_le (q.center 1)]⟩,
      ⟨by linarith [(abs_le.mp h₀).2, le_abs_self (q.center 0)],
        by linarith [(abs_le.mp h₁).2, le_abs_self (q.center 1)]⟩⟩
  exact ((measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top).ne

private theorem volume_slab {q : UnitCube} {l u : ℝ} :
    volume (q.closedTile ∩ {p | p 2 ∈ Ioc l u}) =
      ∫⁻ z in Ioc l u, volume (q.sectionAt z) := by
  rw [volume_eq_lintegral_slice (S := q.closedTile ∩ {p | p 2 ∈ Ioc l u})
    (q.isClosed_closedTile.measurableSet.inter
    (measurableSet_Ioc.preimage (measurable_pi_apply 2))), ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ Ioc l u
  · rw [indicator_of_mem hz]
    congr 1
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  · rw [indicator_of_notMem hz]
    have he : atHeight z ⁻¹' (q.closedTile ∩ {p | p 2 ∈ Ioc l u}) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun p hp => hz hp.2
    rw [he, measure_empty]

/-- A common lower bound for the areas of the sections bounds the volume of the slab. -/
theorem slab_volume_lower (q : UnitCube) {l u m : ℝ} (hlu : l ≤ u) (hm : 0 ≤ m)
    (h : ∀ z ∈ Ioc l u, m ≤ volume.real (q.sectionAt z)) :
    m * (u - l) ≤ volume.real (q.closedTile ∩ {p | p 2 ∈ Ioc l u}) := by
  have hh := setLIntegral_mono' (μ := volume) measurableSet_Ioc (f := fun _ : ℝ => ENNReal.ofReal m)
    (g := fun z => volume (q.sectionAt z)) (fun z hz => by
      rw [← ENNReal.ofReal_toReal (q.section_finite z)]
      exact ENNReal.ofReal_le_ofReal (h z hz))
  rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hm, ← volume_slab] at hh
  have hfin : volume (q.closedTile ∩ {p | p 2 ∈ Ioc l u}) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt (by simp)).ne
  simpa [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hm (sub_nonneg.mpr hlu))] using
    ENNReal.toReal_mono hfin hh

/-- The corresponding upper bound for a slab with uniformly bounded section areas. -/
theorem slab_volume_upper (q : UnitCube) {l u M : ℝ} (hlu : l ≤ u) (hM : 0 ≤ M)
    (h : ∀ z ∈ Ioc l u, volume.real (q.sectionAt z) ≤ M) :
    volume.real (q.closedTile ∩ {p | p 2 ∈ Ioc l u}) ≤ M * (u - l) := by
  have hh := setLIntegral_mono' (μ := volume) measurableSet_Ioc
    (f := fun z => volume (q.sectionAt z))
    (g := fun _ : ℝ => ENNReal.ofReal M) (fun z hz => by
      rw [← ENNReal.ofReal_toReal (q.section_finite z)]
      exact ENNReal.ofReal_le_ofReal (h z hz))
  rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hM, ← volume_slab] at hh
  simpa [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hM (sub_nonneg.mpr hlu))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

end UnitCube
end SquarePacking.CubePacking
