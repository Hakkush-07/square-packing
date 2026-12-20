module

public import SquarePacking.WastedSpace.GridThreshold.PhasePrediction
public import SquarePacking.Transport.FlowDerivativeBounds

/-! # Derivatives of the two physical grid-phase lifts

The transverse variation of the rate controls both line integrals and their
interaction. The total mass of the rate uses the angular energy of the original tiles.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff NNReal

namespace SquarePacking.WastedSpace

local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- A weight which vanishes on upright squares receives no mass from
the exterior tiles of the completion. Averaging preserves its integral. -/
theorem averaged_completion_mass {n : ℕ} {a : ℝ} (P : Packing (Fin n) a a)
    (ha : 0 ≤ a) (W : UnitSquare → ℝ) (axis : ∀ q, q.inclination = 0 → W q = 0) :
    let tile := P.pinwheelCompletion
    Integrable (averagedTileField tile (W ∘ tile)) ∧
      (∫ z, averagedTileField tile (W ∘ tile) z) = ∑ i, W (P.tile i) := by
  intro tile
  let f := tileField tile (W ∘ tile)
  have hd := P.pinwheelCompletion_disjoint ha ha
  have eqn : f = P.weightDensity (W ∘ P.tile) := by
    funext p
    by_cases h : ∃ i, p ∈ (P.tile i).openTile
    · obtain ⟨i, hi⟩ := h
      exact (tileField_of_mem tile hd _ (i := Sum.inl i) hi).trans
        (P.weightDensity_of_mem (W ∘ P.tile) hi).symm
    · rw [P.weightDensity_of_outside _ (not_exists.mp h)]
      by_cases e : ∃ i, p ∈ (tile i).openTile
      · obtain ⟨i | ⟨v, z⟩, hi⟩ := e
        · exact (h ⟨i, hi⟩).elim
        · rw [show f p = _ from tileField_of_mem tile hd (W ∘ tile) hi]
          exact axis _ (gridSquare_inclination (v.gridIndex z))
      · exact tileField_of_outside _ _ (not_exists.mp e)
  have hraw : Integrable f := eqn ▸ P.integrable_weightDensity _
  have ker : Integrable orientationKernel (volume : Measure Point) :=
    contDiff_orientationKernel.continuous.integrable_of_hasCompactSupport
      hasCompactSupport_orientationKernel
  refine ⟨hraw.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) ker, ?_⟩
  change (∫ p, convolution f orientationKernel (ContinuousLinearMap.mul ℝ ℝ) volume p) = _
  rw [integral_convolution _ hraw ker, integral_orientationKernel, eqn, P.integral_weightDensity]
  exact mul_one _

/-- The physical phase speed has compact support and its total mass is at most
the angular energy of the original packing. -/
theorem gridPhaseSpeed_mass_le {n : ℕ} {a τ : ℝ} (P : Packing (Fin n) a a)
    (ha : 0 ≤ a) (ht : 0 ≤ τ) :
    HasCompactSupport (gridPhaseSpeed P.pinwheelCompletion τ) ∧
      ∫ p, gridPhaseSpeed P.pinwheelCompletion τ p ≤ P.angularEnergy := by
  let tile := P.pinwheelCompletion
  let W (q : UnitSquare) := cappedSecant τ q.inclination
  have hd := P.pinwheelCompletion_disjoint ha ha
  have hk := (hasCompactSupport_orientationFields tile hd (isCompact_Icc.prod isCompact_Icc)
    P.pinwheelCompletion_tilted).1
  obtain ⟨K, hK, hz⟩ := exists_compact_iff_hasCompactSupport.mpr hk
  have compact : HasCompactSupport (gridPhaseSpeed tile τ) := by
    apply exists_compact_iff_hasCompactSupport.mp ⟨K, hK, ?_⟩
    intro x hx
    have v := gridPhaseSpeed_mem tile hd ht x
    rw [hz x hx, mul_zero] at v
    exact le_antisymm v.2 v.1
  refine ⟨compact, ?_⟩
  change (∫ z, averagedTileField tile (W ∘ tile) z) ≤ _
  rw [(averaged_completion_mass P ha W (fun q h => by
    simp [W, cappedSecant, h, min_eq_left ht])).2]
  apply Finset.sum_le_sum
  intro i _
  let α := (P.tile i).inclination
  have m : 0 ≤ min α τ := le_min (P.tile i).inclination_nonneg ht
  exact (AboveInt.inv_cos_sub_one_le_sq m ((min_le_left ..).trans (P.tile i).inclination_le)).trans
    (pow_le_pow_left₀ m (min_le_left ..) 2)

/-- Along each section the total transverse derivative of the predicted lift is
controlled by the variation of the physical rate. The product estimate holds
for the same two lifts, without discarding any trajectories. -/
theorem exists_gridPhaseLift_derivative_bounds :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 < ε → ε ≤ η →
      ∀ (P : Packing (Fin n) a a),
      let tile := P.pinwheelCompletion
      let τ := Real.sqrt ε
      let D := ε * P.waste + τ * AboveInt.nonSlitWaste P ε
      ∀ (s : TransportDirection → ℝ)
        (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * τ)) (s d)),
        let u := fun d => (F d).predictedLift (gridPhaseRate d tile τ)
        (∀ d y, (∫⁻ x, ENNReal.ofReal |transverseDerivative (u d) (x, y)|) ≤
          ENNReal.ofReal (C * D)) ∧
        (∀ d, (∫⁻ p, ENNReal.ofReal |fderiv ℝ (u d) p (0, 1)|) ≤
          ENNReal.ofReal (C * (P.waste ^ 2 + P.waste * D))) ∧
        (∫⁻ p : Point, ENNReal.ofReal |transverseDerivative (u .vertical) p| *
          ENNReal.ofReal |transverseDerivative (u .horizontal) p.swap|) ≤
          ENNReal.ofReal ((C * D) ^ 2) := by
  obtain ⟨B, η, hB, hη, grad⟩ := exists_gridPhaseSpeed_gradient_bound
  obtain ⟨J, hJ, vary⟩ := exists_integral_orientationGradient_bound.{0}
  obtain ⟨A, hA, energy⟩ := exists_realPacking_angularEnergy_bound.{0}
  let C := max B (max A (J * B))
  have bC : B ≤ C := le_max_left ..
  have aC : A ≤ C := (le_max_left ..).trans (le_max_right ..)
  have jbC : J * B ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C, min η (1 / 256), hB.trans_le bC, lt_min hη (by norm_num), ?_⟩
  intro n a ε ha he hes P tile τ D s F u
  have ht : 0 ≤ τ := Real.sqrt_nonneg ε
  have sq : τ ^ 2 = ε := Real.sq_sqrt he.le
  have small : τ ≤ 1 / 16 := by nlinarith [hes.trans (min_le_right ..)]
  have hd := P.pinwheelCompletion_disjoint ha ha
  have vol := P.volume_pinwheelCompletion_uncovered ha
  have fin := vol ▸ ENNReal.ofReal_ne_top (r := P.waste)
  have hE := P.waste_nonneg ha ha
  have hY : 0 ≤ AboveInt.nonSlitWaste P ε := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := add_nonneg (mul_nonneg he.le hE) (mul_nonneg ht hY)
  let f := transportSlope tile (2 * τ)
  let q := gridPhaseSpeed tile τ
  have cf : ContDiff ℝ 1 f := (contDiff_transportSlope tile hd _).of_le (by simp)
  have cq : ContDiff ℝ 1 q := (contDiff_gridPhaseSpeed tile hd ht).of_le (by simp)
  have cb (d : TransportDirection) : ContDiff ℝ 1 (d.velocity tile (2 * τ)) :=
    (d.contDiff_velocity tile hd _).of_le (by simp)
  have cr (d : TransportDirection) : ContDiff ℝ 1 (gridPhaseRate d tile τ) :=
    (contDiff_gridPhaseRate d tile hd ht).of_le (by simp)
  obtain ⟨iq, gradq⟩ := grad ha he.le (hes.trans (min_le_left ..)) P
  have transverse (d : TransportDirection) :
      (∫⁻ p, ENNReal.ofReal |transverseDerivative (gridPhaseRate d tile τ) p|) ≤
        ENNReal.ofReal (B * D) := by
    have bound (p : Point) : |transverseDerivative (gridPhaseRate d tile τ) p| ≤
        ‖fderiv ℝ q (d.physical p)‖ := by
      have r := (fderiv ℝ (gridPhaseRate d tile τ) p).le_opNorm ((1, 0) : Point)
      rw [show ‖((1, 0) : Point)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at r
      have op : fderiv ℝ (gridPhaseRate d tile τ) p = -fderiv ℝ (q ∘ d.physical) p :=
        ((cq.differentiable_one.comp d.physical.toContinuousLinearEquiv.differentiable
          p).hasFDerivAt.neg).fderiv
      exact r.trans_eq (by rw [op, norm_neg, d.norm_fderiv_physical cq.differentiable_one])
    apply (lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (bound p))).trans
    rw [d.lintegral_physical (fun p => ENNReal.ofReal ‖fderiv ℝ q p‖),
      ← ofReal_integral_eq_lintegral_ofReal iq (ae_of_all _ fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal gradq
  have scale := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right bC hD)
  refine ⟨fun d y => ((F d).lintegral_transverse_predictedLift_le (cb d) (cr d) y).trans
    ((transverse d).trans scale), ?_, ?_⟩
  · intro d
    obtain ⟨kq, mass⟩ := gridPhaseSpeed_mass_le P ha ht
    have pos (p : Point) := (gridPhaseSpeed_mem tile hd ht p).1
    have mrate : (∫⁻ p, ENNReal.ofReal |gridPhaseRate d tile τ p|) ≤
        ENNReal.ofReal (A * P.waste ^ 2) := by
      simp only [gridPhaseRate, abs_neg, abs_of_nonneg (pos _)]
      rw [d.lintegral_physical (fun p => ENNReal.ofReal (q p)),
        ← ofReal_integral_eq_lintegral_ofReal (cq.continuous.integrable_of_hasCompactSupport kq)
          (ae_of_all _ pos)]
      exact ENNReal.ofReal_le_ofReal (mass.trans (energy (Fin n) P ha ha))
    let M (y : ℝ) := ENNReal.ofReal (d.sectionSup f y)
    have kf : HasCompactSupport f :=
      (hasCompactSupport_orientationFields tile hd (isCompact_Icc.prod isCompact_Icc)
        P.pinwheelCompletion_tilted).2.comp_left (smoothSaturation_zero _)
    have im := d.sectionSup_budget cf kf (integrable_gradient cf kf)
    have hm := d.sectionSup_properties cf.continuous kf
    have dest (p : Point) : ENNReal.ofReal |d.velocity tile (2 * τ) p| ≤ M p.2 := by
      apply ENNReal.ofReal_le_ofReal
      cases d with
      | vertical => simpa [M, f, TransportDirection.physical] using hm.2.1 p
      | horizontal => simpa [M, f, TransportDirection.physical] using hm.2.1 p
    obtain ⟨_, i₀, jbound⟩ := vary _ tile hd fin
    have comp := integral_mono (integrable_gradient cf kf) i₀
      (norm_gradient_transportSlope_le tile hd _)
    rw [vol, ENNReal.toReal_ofReal hE] at jbound
    have proj : (∫⁻ y, M y) ≤ ENNReal.ofReal (J * P.waste) := by
      rw [← ofReal_integral_eq_lintegral_ofReal im.1 (ae_of_all _ hm.2.2)]
      exact ENNReal.ofReal_le_ofReal (im.2.trans (comp.trans
        ((le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)).trans jbound)))
    apply ((F d).lintegral_time_predictedLift_le (cb d) (cr d) hm.1.ennreal_ofReal dest).trans
    apply (add_le_add mrate (mul_le_mul proj (transverse d) bot_le bot_le)).trans
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_le_mul_of_nonneg_right aC (sq_nonneg P.waste),
      mul_le_mul_of_nonneg_right jbC (mul_nonneg hE hD)]
  · have strict : 0 < τ := Real.sqrt_pos_of_pos he
    have cap (p : Point) : ‖f p‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
      have := abs_smoothSaturation_le (by positivity : 0 < 2 * τ) (averagedSlope tile p)
      change |smoothSaturation (2 * τ) (averagedSlope tile p)| ≤ _
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      linarith
    have joint {v h : Point → ℝ} (ev : v = fun p => -f p) (eh : h = fun p => f p.swap)
        (V : TransverseFlow v (s .vertical)) (H : TransverseFlow h (s .horizontal)) :
        (∫⁻ p : Point, ENNReal.ofReal |transverseDerivative
            (V.predictedLift (gridPhaseRate .vertical tile τ)) p| *
          ENNReal.ofReal |transverseDerivative
            (H.predictedLift (gridPhaseRate .horizontal tile τ)) p.swap|) ≤
        (∫⁻ p, ENNReal.ofReal |transverseDerivative (gridPhaseRate .vertical tile τ) p|) *
          ∫⁻ p, ENNReal.ofReal |transverseDerivative (gridPhaseRate .horizontal tile τ) p| := by
      subst v; subst h
      exact V.lintegral_transverse_predictedLift_product H cf (cr .vertical) (cr .horizontal)
        (by norm_num : (1 / 2 : ℝ≥0) < 1) cap
    apply (joint (v := TransportDirection.vertical.velocity tile (2 * τ))
      (h := TransportDirection.horizontal.velocity tile (2 * τ))
      (funext fun _ => TransportDirection.vertical_velocity ..)
      (funext fun _ => TransportDirection.horizontal_velocity ..)
      (F .vertical) (F .horizontal)).trans
    rw [pow_two (C * D), ENNReal.ofReal_mul (mul_nonneg (hB.trans_le bC).le hD)]
    exact mul_le_mul ((transverse _).trans scale) ((transverse _).trans scale) bot_le bot_le

end SquarePacking.WastedSpace
