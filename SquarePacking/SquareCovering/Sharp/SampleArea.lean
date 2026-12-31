module

public import SquarePacking.SquareCovering.Sharp.GoodPaths
public import SquarePacking.WastedSpace.SharpWaste.Spans.PairCoordinates
import Mathlib.Tactic.Linarith

/-! # Area bounds for either endpoint of a sampled pair -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ H s r a h : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}
  {I G : Set ℝ} {Y : ℝ → ℝ}

theorem translate_launch (mg : MeasurableSet G) (h : ℝ) :
    LaunchMap (fun y => y + h) G |h| := by
  have mp := measurePreserving_add_right (volume : Measure ℝ) h
  have emb := (Homeomorph.addRight h).measurableEmbedding
  exact ⟨mp.measurable, emb.measurableSet_image' mg, fun y _ => .inl (by simp),
    fun q _ => (mp.setLIntegral_comp_emb emb q G).le⟩

private theorem section_marginal (budget : TransportBound t L δ H d F r D)
    (cv : ContDiff ℝ 1 v) (ha : a ∈ Icc s r) (nh : 0 ≤ H) (small : H ≤ 1 / 2)
    (mg : MeasurableSet G) (good : ∀ y ∈ G, D (F.label (y, a)) ≤ H)
    {u : ℝ} (hu : u ∈ Icc s r) (q : ℝ → ℝ≥0∞) :
    (∫⁻ y in G, q (move F a u y)) ≤ ENNReal.ofReal (1 + 4 * H) * ∫⁻ y, q y := by
  rw [← lintegral_indicator mg, ← F.lintegral_section cv a, ← F.lintegral_section cv u q,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases m : F.position a y ∈ G
  · simp only [indicator_of_mem m, move, F.label_position, ← mul_assoc]
    have le := good _ m
    rw [F.label_position] at le
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hi : F.jacobian a y ≤ 1 + H := by linarith [(abs_le.mp (budget.jac y a ha)).2]
    have lo : 1 / 2 ≤ F.jacobian u y := by linarith [(abs_le.mp (budget.jac y u hu)).1]
    nlinarith [(abs_le.mp (budget.jac y u hu)).1]
  rw [indicator_of_notMem m, mul_zero]
  exact zero_le

/-- Move physical heights from the sampling section along the flow. Both
the initial and final Jacobians are charged, giving a density tending to
one as the trajectory cutoff tends to zero. -/
theorem sample_marginal (budget : TransportBound t L δ H d F r D)
    (cv : ContDiff ℝ 1 v) (ha : a ∈ Icc s r) (nh : 0 ≤ H) (small : H ≤ 1 / 2)
    (start : LaunchMap Y G h) (good : ∀ y ∈ G, D (F.label (Y y, a)) ≤ H)
    (mi : MeasurableSet I) (sub : I ⊆ Icc s r) :
    (pathMeasure I G).map (flight F a Y) ≤ ENNReal.ofReal (1 + 4 * H) • volume := by
  have safe : ∀ z ∈ Y '' G, D (F.label (z, a)) ≤ H := by
    rintro _ ⟨y, hy, rfl⟩
    exact good y hy
  have mf := flight_measurable (F := F) (y := a) cv start.measurable
  have area (q : Point → ℝ≥0∞) (mq : Measurable q) :
      (∫⁻ z, q (flight F a Y z) ∂pathMeasure I G) ≤
        ENNReal.ofReal (1 + 4 * H) * ∫⁻ z, q z := by
    rw [pathMeasure, lintegral_prod _ (show Measurable (fun z => q (flight F a Y z))
      from mq.comp mf).aemeasurable, Measure.volume_eq_prod, lintegral_prod _ mq.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply le_trans _ (setLIntegral_le_lintegral I _)
    apply setLIntegral_mono' mi
    intro u hu
    have mm := flight_measurable (F := F) (y := a) cv (measurable_id : Measurable (@id ℝ))
    apply (start.integral (fun y => q (flight F a id (u, y)))
      (mq.comp (mm.comp (measurable_const.prodMk measurable_id')))).trans
    exact section_marginal budget cv ha nh small start.image safe (sub hu) (fun y => q (u, y))
  refine Measure.le_iff.mpr fun X mx => ?_
  have b := area (X.indicator fun _ => 1) (measurable_const.indicator mx)
  rw [← lintegral_map (measurable_const.indicator mx) mf, lintegral_indicator mx,
    setLIntegral_const, one_mul, lintegral_indicator mx, setLIntegral_const, one_mul] at b
  exact b

end SquarePacking.SquareCovering.Sharp
