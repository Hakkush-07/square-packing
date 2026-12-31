module

public import SquarePacking.SquareCovering.Rigidity.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restricting the section estimates to pixels in one tilt band -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Control

variable {n : ℕ} {t : Fin n → UnitSquare} {L u H : ℝ} {f F : Point → ℝ}

private theorem section_cost {a : ℝ → ℝ} (hi : Integrable a) (pos : ∀ x, 0 ≤ a x)
    (hH : 0 ≤ H) (hu : 0 < u) (hb : Integrable F)
    (cap : ∀ᵐ x : ℝ, col F x ≤ H) (outside : ∀ᵐ x : ℝ, a x ≤ u / 2 → ∀ y, F (x, y) = 0) :
    u * (∫ p, F p) ≤ 2 * H * ∫ x, a x := by
  have hp : Integrable F ((volume : Measure ℝ).prod volume) := hb
  rw [Measure.volume_eq_prod, integral_prod F hp, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae (hp.integral_prod_left.const_mul _) (hi.const_mul _)
  filter_upwards [cap, outside] with x hc ho
  change u * col F x ≤ 2 * H * a x
  rcases le_or_gt (a x) (u / 2) with small | high
  · simp only [col, ho small, integral_zero, mul_zero]
    exact mul_nonneg (by positivity) (pos _)
  · linarith only [mul_le_mul_of_nonneg_left hc hu.le, mul_le_mul_of_nonneg_left high.le hH]

/-- A column estimate on the phase defect only has to be integrated
over the projection of the band onto the horizontal axis. -/
theorem by_columns (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (hu : 0 < u) (hH : 0 ≤ H) (hi : Integrable F)
    (sub : ∀ p, p ∉ band t L u → F p = 0) (cap : ∀ᵐ x : ℝ, col F x ≤ H) :
    u * (∫ p, F p) ≤ 2 * H * ∫ p, f p := by
  rw [← h.cols.2]
  apply section_cost h.cols.1 h.col_nonneg hH hu hi cap
  filter_upwards [col_bound h hl c] with x hx small y
  exact sub _ fun hp => hp.2.1.not_ge ((hx y).trans small)

theorem by_rows (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (hu : 0 < u) (hH : 0 ≤ H) (hi : Integrable F)
    (sub : ∀ p, p ∉ band t L u → F p = 0) (cap : ∀ᵐ y : ℝ, row F y ≤ H) :
    u * (∫ p, F p) ≤ 2 * H * ∫ p, f p := by
  rw [← h.rows.2, Measure.volume_eq_prod, ← integral_prod_swap]
  apply section_cost h.rows.1 h.row_nonneg hH hu hi.swap cap
  filter_upwards [row_bound h hl c] with y hy small x
  exact sub _ fun hp => hp.2.1.not_ge ((hy x).trans small)

theorem finite_band (t : Fin n → UnitSquare) (hl : 0 ≤ L) (u : ℝ) :
    volume (band t L u) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Packing.volume_rect hl]; exact ENNReal.ofReal_ne_top)
    (measure_mono (inter_subset_left : band t L u ⊆ rect L L))

/-- The part of the band where a square window of radius `w` stays
inside the target. It may be empty, even if the band is nonempty. -/
def interiorBand (t : Fin n → UnitSquare) (L u w : ℝ) :=
  band t L u ∩ (Ioo w (L - w) ×ˢ Ioo w (L - w))

theorem measurable_interiorBand (t : Fin n → UnitSquare) (L u w : ℝ) :
    MeasurableSet (interiorBand t L u w) :=
  (measurable_band t L u).inter (measurableSet_Ioo.prod measurableSet_Ioo)

/-- The four wall strips cost at most a constant times the excess
when `w` is a constant multiple of `1/u`, including when they overlap. -/
theorem collar (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (hu : 0 < u) {w : ℝ} (hw : 0 ≤ w) :
    u ^ 2 * volume.real (band t L u) ≤ u ^ 2 * volume.real (interiorBand t L u w) +
      8 * (u * w) * ∫ p, f p := by
  let J := Ioo w (L - w)
  let D := Icc 0 L \ J
  have sub : J ⊆ Icc 0 L := fun x hx =>
    ⟨hw.trans hx.1.le, hx.2.le.trans (sub_le_self _ hw)⟩
  have m : MeasurableSet D := measurableSet_Icc.diff measurableSet_Ioo
  have width : volume.real D ≤ 2 * w := by
    unfold D
    rw [measureReal_sdiff sub measurableSet_Ioo measure_Icc_lt_top.ne,
      Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, max_eq_left hl]
    linarith only [le_max_left (L - w - w) 0]
  let S := band t L u
  let X := S ∩ Prod.fst ⁻¹' D
  let Y := S ∩ Prod.snd ⁻¹' D
  have mx : MeasurableSet X := (measurable_band t L u).inter (m.preimage measurable_fst)
  have my : MeasurableSet Y := (measurable_band t L u).inter (m.preimage measurable_snd)
  have fin := finite_band t hl u
  have test {Q : Set Point} (mq : MeasurableSet Q) (sq : Q ⊆ S) :
      Integrable (Q.indicator (1 : Point → ℝ)) :=
    (integrable_indicator_iff mq).mpr (integrableOn_const
      (ne_top_of_le_ne_top fin (measure_mono sq)))
  have cap (g : ℝ → Point) {Q : Set Point} (e : g ⁻¹' Q ⊆ D) (mg : Measurable g)
      (mq : MeasurableSet Q) : (∫ x, Q.indicator (1 : Point → ℝ) (g x)) ≤ 2 * w := by
    change (∫ x, (g ⁻¹' Q).indicator (1 : ℝ → ℝ) x) ≤ _
    rw [integral_indicator_one (mq.preimage mg)]
    exact (measureReal_mono e (ne_top_of_le_ne_top measure_Icc_lt_top.ne
      (measure_mono sdiff_subset))).trans width
  have pos : 0 ≤ 2 * w := by positivity
  have left := by_rows h hl c hu pos (test mx inter_subset_left)
    (fun _ hp => indicator_of_notMem (fun hx : _ ∈ X => hp hx.1) _)
    (ae_of_all _ fun y => cap (fun x => (x, y)) (fun _ hx => hx.2)
      (measurable_id.prodMk measurable_const) mx)
  have top := by_columns h hl c hu pos (test my inter_subset_left)
    (fun _ hp => indicator_of_notMem (fun hy : _ ∈ Y => hp hy.1) _)
    (ae_of_all _ fun x => cap (fun y => (x, y)) (fun _ hy => hy.2)
      (measurable_const.prodMk measurable_id) my)
  rw [integral_indicator_one mx] at left
  rw [integral_indicator_one my] at top
  have cover : S \ interiorBand t L u w ⊆ X ∪ Y := by
    rintro p ⟨hp, miss⟩
    by_cases hx : p.1 ∈ J
    · exact Or.inr ⟨hp, hp.1.2, fun hy => miss ⟨hp, hx, hy⟩⟩
    · exact Or.inl ⟨hp, hp.1.1, hx⟩
  have union : X ∪ Y ⊆ S := union_subset inter_subset_left inter_subset_left
  have area := (measureReal_mono cover (ne_top_of_le_ne_top fin (measure_mono union))).trans
    (measureReal_union_le X Y)
  have inside : interiorBand t L u w ⊆ S := inter_subset_left
  rw [measureReal_sdiff inside (measurable_interiorBand t L u w) fin] at area
  unfold S at area
  linarith only [mul_le_mul_of_nonneg_left area (sq_nonneg u),
    mul_le_mul_of_nonneg_left left hu.le, mul_le_mul_of_nonneg_left top hu.le]

end Rigidity

end SquarePacking.SquareCovering
