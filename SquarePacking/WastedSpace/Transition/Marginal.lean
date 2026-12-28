module

public import SquarePacking.WastedSpace.Transition.Slice
public import SquarePacking.Transport.SectionGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Freezing a single transverse mask on a rotated tile -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Real

variable {d r : ℝ} {a : ℝ → ℝ}

def marginalError (r : ℝ) (a : ℝ → ℝ) (y : ℝ) (z : Point) :=
  signal r z.1 * (a z.2 - a y)

theorem marginal_integrable (ha : Mask d a) (hd : 0 ≤ d) (hu : r ≤ 1 / 2) (y : ℝ)
    {S : Set Point} (fin : volume S ≠ ⊤) {g : Point → Point} (mg : Measurable g) :
    IntegrableOn (fun z => marginalError r a y (g z)) S := by
  have ms : Measurable (signal r) := measurable_const.sub (measurable_weight r)
  have mf : Measurable (fun z => marginalError r a y (g z)) :=
    (ms.comp mg.fst).mul (((ha.cont hd).measurable.comp mg.snd).sub measurable_const)
  apply IntegrableOn.of_bound (lt_top_iff_ne_top.mpr fin) mf.aestronglyMeasurable 1
  refine ae_of_all _ fun z => ?_
  simp only [Real.norm_eq_abs, marginalError, abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) _).trans (signal_abs hu _)
  obtain ⟨l,h⟩ := ha.range (g z).2
  obtain ⟨u,v⟩ := ha.range y
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem short_angle (ha : Mask d a) (hd : 0 ≤ d) (hr : 0 ≤ r) (hu : r ≤ 1 / 2)
    (q : UnitSquare) (angle : |q.angle| ≤ π / 4) :
    |∫ z in q.closedTile, marginalError r a q.center.2 z| ≤
      d * (3 * |q.angle| ^ 2 + 2 * r ^ 2) := by
  let g := fun z : Point => q.verticalLine z.1 z.2
  let f := marginalError r a q.center.2
  have eq := q.measurePreserving_coord.setIntegral_preimage_emb
    (q.continuous_coord.measurable.measurableEmbedding q.coord_injective) (f ∘ g) (axis ×ˢ axis)
  have fg (z : Point) : (f ∘ g) (q.coord z) = f z := by simp [g, q.verticalLine_coord]
  simp only [fg] at eq
  have mg : Continuous g := by unfold g UnitSquare.verticalLine; fun_prop
  have sub : IsCompact (axis ×ˢ axis) := isCompact_Icc.prod isCompact_Icc
  have fi := marginal_integrable ha hd hu q.center.2 sub.measure_lt_top.ne mg.measurable
  change IntegrableOn (f ∘ g) _ at fi
  change |∫ z in q.coord ⁻¹' (axis ×ˢ axis), f z| ≤ _
  rw [eq]
  unfold IntegrableOn at fi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at fi ⊢
  rw [integral_prod_symm _ fi, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  let C := d * (3 * |q.angle| ^ 2 + 2 * r ^ 2)
  refine le_trans (b := ∫ _ in axis, C) ?_ (by rw [setIntegral_const, axis_length, one_smul])
  apply setIntegral_mono_on fi.integral_prod_right.norm
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
  intro t ht
  have ct := cos_le_one q.angle
  have low : 1 / 2 ≤ cos q.angle := by
    have h : |q.angle| ≤ 1 := by linarith [pi_le_four]
    nlinarith [one_sub_sq_div_two_le_cos (x := q.angle), sq_abs q.angle,
      pow_le_one₀ (abs_nonneg _) h (n := 2)]
  have len : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have near : |q.center.2 + t * cos q.angle - q.center.2| ≤ 1 := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by linarith : 0 ≤ cos q.angle)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ct).trans len
  have bound := slice_mask ha hd hr hu low ct (abs_sin_le_abs (x := q.angle))
    (by rw [sq_abs]; linarith [one_sub_sq_div_two_le_cos (x := q.angle)])
    (q.center.1 - t * sin q.angle) _ _ near
  have z (u : ℝ) : g (u,t) =
      (q.center.1 - t * sin q.angle + cos q.angle * u,
        q.center.2 + t * cos q.angle + sin q.angle * u) := by
    ext <;> simp only [g, UnitSquare.verticalLine] <;> ring
  simpa only [Real.norm_eq_abs, Function.comp_apply, z, f, marginalError] using bound

theorem marginal (ha : Mask d a) (hd : 0 ≤ d) (hr : 0 ≤ r) (hu : r ≤ 1 / 2)
    (q : UnitSquare) :
    |∫ z in q.closedTile, marginalError r a q.center.2 z| ≤
      d * (3 * q.inclination ^ 2 + 2 * r ^ 2) ∧
    |∫ z in q.closedTile, marginalError r a q.center.1 z.swap| ≤
      d * (3 * q.inclination ^ 2 + 2 * r ^ 2) := by
  have h : |q.canonical.angle| ≤ π / 4 := q.abs_signedAngle.trans_le q.inclination_le
  constructor
  · have u := short_angle ha hd hr hu q.canonical h
    rw [q.closedTile_canonical] at u
    simpa only [UnitSquare.canonical, q.abs_signedAngle] using u
  have hs : |q.canonical.swapAxes.angle| ≤ π / 4 := by
    simpa only [UnitSquare.swapAxes, abs_neg] using h
  have u := short_angle ha hd hr hu q.canonical.swapAxes hs
  have swap : MeasurePreserving (Prod.swap : Point → Point) volume volume :=
    Measure.measurePreserving_swap
  rw [q.canonical.closedTile_swapAxes, q.closedTile_canonical] at u
  have eq := swap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
    (fun z => marginalError r a q.center.1 z.swap) q.closedTile
  simp only [Prod.swap_swap] at eq
  rw [← eq]
  simpa only [UnitSquare.canonical, UnitSquare.swapAxes, abs_neg, q.abs_signedAngle,
    Prod.snd_swap] using u

end SquarePacking.WastedSpace.Transition
