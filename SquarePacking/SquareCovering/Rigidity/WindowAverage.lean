module

public import SquarePacking.SquareCovering.Rigidity.LocalTiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging the local costs over centers of windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

variable {f : Point → ℝ}

local instance : (volume : Measure Point).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

local instance : (volume : Measure Point).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Integrate translations along a segment or over a square. Only
integrability, not pointwise measurability of the control, is required. -/
private theorem translates {α : Type} [MeasureSpace α] {D : Set α}
    (fin : volume D ≠ ⊤) {v : α → Point} (mv : Measurable v) (hi : Integrable f) :
    Integrable (fun p => ∫ a in D, f (v a + p)) ∧
    (∫ p, ∫ a in D, f (v a + p)) = volume.real D * ∫ p, f p := by
  let ν := volume.restrict D
  have : IsFiniteMeasure ν := ⟨by simp [ν, fin.lt_top]⟩
  let X (z : α × Point) := v z.1 + z.2
  have mx : Measurable X := (mv.comp measurable_fst).add measurable_snd
  have ac : QuasiMeasurePreserving X (ν.prod volume) volume := by
    refine ⟨mx.aemeasurable, Measure.AbsolutelyContinuous.mk fun S ms null => ?_⟩
    rw [Measure.map_apply mx ms, Measure.prod_apply (mx ms)]
    have zero (a : α) : volume (Prod.mk a ⁻¹' (X ⁻¹' S)) = 0 :=
      ((measurePreserving_add_left volume (v a)).measure_preimage ms.nullMeasurableSet).trans null
    simp_rw [zero]
    exact lintegral_zero
  have prod : Integrable (f ∘ X) (ν.prod volume) := by
    apply (integrable_prod_iff (hi.aestronglyMeasurable.comp_quasiMeasurePreserving ac)).mpr
    refine ⟨ae_of_all _ fun a => hi.comp_add_left (v a), ?_⟩
    change Integrable (fun a => ∫ p, ‖f (v a + p)‖) ν
    simp_rw [integral_add_left_eq_self (fun p => ‖f p‖)]
    exact integrable_const _
  refine ⟨prod.integral_prod_right, ?_⟩
  have e := (integral_prod_symm _ prod).symm.trans (integral_prod _ prod)
  apply e.trans
  change (∫ a in D, ∫ p, f (v a + p)) = _
  simp_rw [integral_add_left_eq_self]
  rw [setIntegral_const, smul_eq_mul]

private theorem shift_span (x : ℝ) (m : ℕ) :
    (fun y => y + x) '' spanAt 0 m = spanAt x m := by
  ext y
  constructor
  · rintro ⟨d, hd, rfl⟩
    constructor <;> linarith only [hd.1, hd.2]
  · intro e
    exact ⟨y - x, by constructor <;> linarith only [e.1, e.2], sub_add_cancel _ _⟩

private theorem shift_line (g : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    (∫ u in spanAt x m, g u) = ∫ v in spanAt 0 m, g (v + x) := by
  rw [← shift_span x m]
  exact (measurePreserving_add_right volume x).setIntegral_image_emb
    (MeasurableEquiv.addRight x).measurableEmbedding _ _

theorem window_average (hi : Integrable f) (m : ℕ) :
    Integrable (fun z => ∫ p in window z m, f p) ∧
    (∫ z, ∫ p in window z m, f p) = (2 * (m : ℝ)) ^ 2 * ∫ p, f p := by
  have eq (z : Point) : (∫ p in window z m, f p) = ∫ p in window 0 m, f (p + z) := by
    have shape : (fun p => p + z) '' window 0 m = window z m := by
      change Prod.map (fun x => x + z.1) (fun y => y + z.2) ''
        (spanAt 0 m ×ˢ spanAt 0 m) = window z m
      rw [Set.prodMap_image_prod, shift_span, shift_span]
      rfl
    rw [← shape]
    exact (measurePreserving_add_right volume z).setIntegral_image_emb
      (MeasurableEquiv.addRight z).measurableEmbedding _ _
  simp_rw [eq]
  have e := translates (window_finite 0 m) measurable_id hi
  rw [window, Measure.volume_eq_prod, measureReal_prod_prod, span_length, span_length, ← sq] at e
  exact e

theorem horizontal_average (hi : Integrable f) (m : ℕ) :
    Integrable (fun z : Point => ∫ x in spanAt z.1 m, f (x, z.2)) ∧
    (∫ z : Point, ∫ x in spanAt z.1 m, f (x, z.2)) = 2 * (m : ℝ) * ∫ p, f p := by
  have e := translates (show volume (spanAt 0 m) ≠ ⊤ from measure_Ioc_lt_top.ne)
    (show Measurable fun x : ℝ => ((x, 0) : Point) from measurable_id.prodMk measurable_const) hi
  rw [span_length] at e
  have eq (z : Point) : (∫ x in spanAt z.1 m, f (x, z.2)) =
      ∫ x in spanAt 0 m, f ((x, 0) + z) := by
    rw [shift_line (fun x => f (x, z.2)) z.1 m]
    rcases z with ⟨a, b⟩
    simp
  simp_rw [eq]
  exact e

theorem vertical_average (hi : Integrable f) (m : ℕ) :
    Integrable (fun z : Point => ∫ y in spanAt z.2 m, f (z.1, y)) ∧
    (∫ z : Point, ∫ y in spanAt z.2 m, f (z.1, y)) = 2 * (m : ℝ) * ∫ p, f p := by
  have e := translates (show volume (spanAt 0 m) ≠ ⊤ from measure_Ioc_lt_top.ne)
    (show Measurable fun y : ℝ => ((0, y) : Point) from measurable_const.prodMk measurable_id) hi
  rw [span_length] at e
  have eq (z : Point) : (∫ y in spanAt z.2 m, f (z.1, y)) =
      ∫ y in spanAt 0 m, f ((0, y) + z) := by
    rw [shift_line (fun y => f (z.1, y)) z.2 m]
    rcases z with ⟨a, b⟩
    simp
  simp_rw [eq]
  exact e

end Rigidity

end SquarePacking.SquareCovering
