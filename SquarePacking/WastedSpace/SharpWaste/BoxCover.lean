module

public import SquarePacking.WastedSpace.SharpWaste.Translations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging local error estimates without choosing a grid

Keep every center where an error integral on a double square is
bounded by the cost on a larger square. Every square meeting the
retained set lies inside one of these double squares. Integrating over
all translates counts every point of the set with equal multiplicity.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem box_overlap {x y : Point} {r R : ℝ} (h : y ∈ box x r) :
    box y R ⊆ box x (R + r) := by
  intro p hp
  obtain ⟨a, b⟩ := mem_box_iff.mp h
  obtain ⟨c, d⟩ := mem_box_iff.mp hp
  exact mem_box_iff.mpr ⟨(abs_sub_le _ y.1 _).trans (add_le_add c a),
    (abs_sub_le _ y.2 _).trans (add_le_add d b)⟩

theorem mem_box_symm {x y : Point} {r : ℝ} (h : y ∈ box x r) : x ∈ box y r := by
  simpa only [mem_box_iff, abs_sub_comm x.1 y.1, abs_sub_comm x.2 y.2] using h

theorem measurable_box_integral {w : Point → ℝ} (mw : Measurable w) (r : ℝ) :
    Measurable (fun z => ∫ p in box z r, w p) := by
  simp_rw [integral_box_translate _ _ w]
  have m : Measurable (fun p : Point × Point => w (p.1 + p.2)) :=
    mw.comp (measurable_fst.add measurable_snd)
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem integral_moving_box {w : Point → ℝ} (mw : Measurable w) (hw : Integrable w)
    {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z => ∫ p in box z r, w p) ∧
    (∫ z, ∫ p in box z r, w p) = (2 * r) ^ 2 * ∫ p, w p := by
  let : IsFiniteMeasure (volume.restrict (box 0 r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (compact_box 0 r).measure_lt_top⟩
  have h := integral_translates (volume.restrict (box 0 r)) measurable_id' mw hw
  rw [measureReal_restrict_apply_univ, area_box 0 hr] at h
  simp_rw [integral_box_translate _ _ w]
  exact h

/-- A measurable majorant at every qualifying center in any bounded domain.
No measurability of the choice of local model is needed. -/
theorem box_cover_bound {w f : Point → ℝ} (mw : Measurable w) (hw : Integrable w)
    (nw : ∀ p, 0 ≤ w p) (mf : Measurable f) (nf : ∀ p, 0 ≤ f p)
    (fi : ∀ z r, IntegrableOn f (box z r)) (D : ℝ) {r R A : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (ha : 0 ≤ A) :
    ∃ g : Point → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧
      (2 * r) ^ 2 * (∫ p, g p) ≤ A * ((2 * (R + r)) ^ 2 * ∫ p, w p) ∧
      ∀ p ∈ box 0 D, (∫ z in box p (2 * r), f z) ≤ A * (∫ z in box p R, w z) →
        g p = f p := by
  let S := box 0 D ∩ {p | (∫ z in box p (2 * r), f z) ≤ A * (∫ z in box p R, w z)}
  have ms : MeasurableSet S := (measurableSet_box _ _).inter
    (measurableSet_le (measurable_box_integral mf _) (measurable_const.mul
      (measurable_box_integral mw _)))
  let g := S.indicator f
  have mg : Measurable g := mf.indicator ms
  have ig : Integrable g := ((fi 0 D).mono_set inter_subset_left).integrable_indicator ms
  have ng : ∀ p, 0 ≤ g p := indicator_nonneg (fun p _ => nf p)
  refine ⟨g, ig, ng, ?_, fun p hp h => indicator_of_mem (show p ∈ S from ⟨hp,h⟩) f⟩
  obtain ⟨i₁, e₁⟩ := integral_moving_box mg ig hr.le
  obtain ⟨i₂, e₂⟩ := integral_moving_box mw hw (add_nonneg hR hr.le)
  rw [← e₁, ← e₂, ← integral_const_mul]
  apply integral_mono i₁ (i₂.const_mul A)
  intro z
  by_cases h : (box z r ∩ S).Nonempty
  · obtain ⟨p, hp, _, cmp⟩ := h
    have sub : box z r ⊆ box p (2 * r) := by rw [two_mul]; exact box_overlap (mem_box_symm hp)
    apply (integral_mono ig.integrableOn (fi z r) (indicator_le_self' (fun x _ => nf x))).trans
    apply (setIntegral_mono_set (fi p _) (ae_of_all _ nf)
      (Filter.Eventually.of_forall sub)).trans
    exact cmp.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hw.integrableOn
      (ae_of_all _ nw) (Filter.Eventually.of_forall (box_overlap hp))) ha)
  have eq : (∫ p in box z r, g p) = 0 := by
    rw [show g = S.indicator f from rfl, setIntegral_indicator ms,
      not_nonempty_iff_eq_empty.mp h, setIntegral_empty]
  apply eq.trans_le
  exact mul_nonneg ha (integral_nonneg nw)

end SquarePacking.WastedSpace.SharpWaste
