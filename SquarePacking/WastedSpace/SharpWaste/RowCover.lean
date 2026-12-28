module

public import SquarePacking.WastedSpace.SharpWaste.StartRow
public import SquarePacking.WastedSpace.SharpWaste.RatioArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A horizontal covering estimate for short traces

A single good center in a row interval pays for the error over
the whole interval. Average all such intervals with multiplicity
equal to their length.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem measurable_rowMass {f : Point → ℝ} (mf : Measurable f) (R : ℝ) :
    Measurable (rowMass f R) := by
  let h := fun p : Point × ℝ => (rowSpan p.1.1 R).indicator
    (fun y => f (y, p.1.2)) p.2
  have m : MeasurableSet {p : Point × ℝ | p.2 ∈ rowSpan p.1.1 R} :=
    (measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const)
      measurable_snd).inter (measurableSet_le measurable_snd
        ((measurable_fst.comp measurable_fst).add measurable_const))
  have mh : Measurable h := Measurable.ite m
    (mf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))) measurable_const
  have eq : rowMass f R = fun p => ∫ y, h (p, y) := by
    ext p
    exact (integral_indicator (s := rowSpan p.1 R) (f := fun y => f (y, p.2))
      measurableSet_Icc).symm
  rw [eq]
  exact mh.stronglyMeasurable.integral_prod_right'.measurable

theorem span_overlap {x y r R : ℝ} (h : y ∈ rowSpan x r) :
    rowSpan y R ⊆ rowSpan x (R + r) :=
  Icc_subset_Icc (by linarith [h.1]) (by linarith [h.2])

theorem row_cover {f w : Point → ℝ}
    (mw : Measurable w) (iw : Integrable w) (nw : ∀ p, 0 ≤ w p)
    (mf : Measurable f) (nf : ∀ p, 0 ≤ f p) {D : ℝ} (ii : IntegrableOn f (box 0 D))
    (rows : ∀ t x R, IntegrableOn (fun y => f (y, t)) (rowSpan x R))
    {r R A : ℝ} (pr : 0 < r) (nr : 0 ≤ R) (na : 0 ≤ A) :
    ∃ g : Point → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧
      2 * r * (∫ p, g p) ≤ A * ((2 * (R + r)) ^ 2 * ∫ p, w p) ∧
      ∀ p ∈ box 0 D, rowMass f (2 * r) p ≤ A * (∫ z in box p R, w z) → g p = f p := by
  let S := box 0 D ∩ {p | rowMass f (2 * r) p ≤ A * ∫ z in box p R, w z}
  have ms : MeasurableSet S := (measurableSet_box _ _).inter
    (measurableSet_le (measurable_rowMass mf _) (measurable_const.mul
      (measurable_box_integral mw _)))
  let g := S.indicator f
  have mg : Measurable g := mf.indicator ms
  have ig : Integrable g := (ii.mono_set inter_subset_left).integrable_indicator ms
  have ng (p) : 0 ≤ g p := indicator_nonneg (fun z _ => nf z) p
  refine ⟨g, ig, ng, ?_, fun p hp h => indicator_of_mem (show p ∈ S from ⟨hp, h⟩) f⟩
  obtain ⟨i, e⟩ := row_mass mg ig pr
  obtain ⟨j, h⟩ := integral_moving_box mw iw (add_nonneg nr pr.le)
  rw [← e, ← h, ← integral_const_mul]
  apply integral_mono i (j.const_mul A)
  intro z
  let L := fun y : ℝ => (y, z.2)
  have ml : Measurable L := measurable_id'.prodMk measurable_const
  change (∫ y in rowSpan z.1 r, (L ⁻¹' S).indicator (fun u => f (L u)) y) ≤ _
  rw [setIntegral_indicator (ms.preimage ml)]
  by_cases non : (rowSpan z.1 r ∩ L ⁻¹' S).Nonempty
  · obtain ⟨x, hx, _, cmp⟩ := non
    have sub : rowSpan z.1 r ⊆ rowSpan x (2 * r) := by
      rw [two_mul]
      exact span_overlap ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have mem : L x ∈ box z r := ⟨hx, by change z.2 - r ≤ z.2; linarith,
      by change z.2 ≤ z.2 + r; linarith⟩
    apply le_trans _ (cmp.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set iw.integrableOn
      (ae_of_all _ nw) (Filter.Eventually.of_forall (box_overlap mem))) na))
    exact setIntegral_mono_set (rows z.2 x _) (ae_of_all _ fun y => nf (L y))
      (Filter.Eventually.of_forall (inter_subset_left.trans sub))
  rw [not_nonempty_iff_eq_empty.mp non, setIntegral_empty]
  exact mul_nonneg na (integral_nonneg nw)

end SquarePacking.WastedSpace.SharpWaste
