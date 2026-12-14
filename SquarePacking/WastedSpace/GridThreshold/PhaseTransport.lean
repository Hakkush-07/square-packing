module

public import SquarePacking.WastedSpace.GridThreshold.PhaseSpeed
public import SquarePacking.Transport.WeightedPrediction

/-! # Transport through the low-inclination region

A trajectory with small Jacobian error and small integrated derivative of the
smooth gate stays in the region where the tile speed is accurate. The measure
of the discarded incoming labels is estimated before measuring phase errors.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace

private theorem observable_labels {b h : Point → ℝ} {s : ℝ} (F : TransverseFlow b s)
    (hb : ContDiff ℝ 1 b) (hh : ContDiff ℝ 1 h) (bnd : ∀ z, ‖b z‖ ≤ 1) :
    ∃ L : Set ℝ, MeasurableSet L ∧
      volume Lᶜ ≤ 2 * (∫⁻ z, ENNReal.ofReal |transverseDerivative b z|) +
        4 * ∫⁻ z, ‖fderiv ℝ h z‖ₑ ∧
      ∀ l ∈ L, ∀ t, (1 / 2 ≤ F.jacobian t l ∧ F.jacobian t l ≤ 2) ∧
        |h (F.position t l, t) - h (l, s)| ≤ 1 / 2 := by
  let w := fun z => ENNReal.ofReal |transverseDerivative b z|
  let v := fun z => ‖fderiv ℝ h z‖ₑ
  let L := F.lowCostLabels w (1 / 2)
  let S := F.lowCostLabels v (1 / 4)
  have mw : Measurable w := (continuous_transverseDerivative hb).abs.measurable.ennreal_ofReal
  have mv : Measurable v := (hh.continuous_fderiv one_ne_zero).measurable.eNorm
  have mL := F.measurableSet_lowCostLabels hb mw (1 / 2)
  have mS := F.measurableSet_lowCostLabels hb mv (1 / 4)
  refine ⟨L ∩ S, mL.inter mS, ?_, ?_⟩
  · rw [compl_inter]
    apply (measure_union_le ..).trans
    apply add_le_add
    · apply (F.volume_compl_lowCostLabels_le hb mw (by norm_num : (0 : ℝ) < 1 / 2)).trans_eq
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num [w, v, div_eq_mul_inv, mul_comm]
    · apply (F.volume_compl_lowCostLabels_le hb mv (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num [w, v, div_eq_mul_inv, mul_comm]
  · rintro l ⟨hl, hl'⟩ t
    have jac (u) := F.jacobian_bounds_of_weightedCost hb (C := 1) zero_le_one
      (by norm_num : (1 : ℝ) * (1 / 2) ≤ 1 / 2) (fun p => by simp [w]) (le_of_lt hl) u
    refine ⟨jac t, ?_⟩
    have hpath (z : Point) : ‖fderiv ℝ h z (b z, 1)‖ₑ ≤ v z := by
      rw [← ofReal_norm, show v z = ENNReal.ofReal ‖fderiv ℝ h z‖ from (ofReal_norm _).symm]
      apply ENNReal.ofReal_le_ofReal
      apply ((fderiv ℝ h z).le_opNorm _).trans
      apply mul_le_of_le_one_right (norm_nonneg _)
      rw [Prod.norm_mk]; exact max_le (bnd z) (by simp)
    have obs := (F.observable_variation_le hh hb.continuous t l).trans (lintegral_mono
      fun u => hpath (F.position u l, u))
    have path := F.trajectory_cost_le_two v (fun u => (jac u).1)
    have out := (obs.trans path).trans (mul_le_mul_right (le_of_lt hl') 2)
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
    apply out.trans_eq
    calc
      2 * ENNReal.ofReal (1 / 4) = ENNReal.ofReal (2 * (1 / 4 : ℝ)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      _ = _ := by norm_num

/-- The integrated transverse distortion of the saturated velocity costs a constant times waste,
uniformly in the saturation level and in the board size. -/
theorem exists_gridVelocity_variation :
    ∃ J > (0 : ℝ), ∀ {n : ℕ} {a : ℝ}, 0 ≤ a → ∀ (P : Packing (Fin n) a a)
      (d : TransportDirection) (r : ℝ),
      (∫⁻ p, ENNReal.ofReal |transverseDerivative (d.velocity P.pinwheelCompletion r) p|) ≤
        ENNReal.ofReal (J * P.waste) := by
  obtain ⟨J, hJ, deriv⟩ := TransportDirection.exists_fderiv_bound.{0}
  let A := J * (diskArea 10).toReal + 1
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro n a ha P d r
  let tile := P.pinwheelCompletion
  let b := d.velocity tile r
  have hd := P.pinwheelCompletion_disjoint ha ha
  have jcost (z : Point) : ENNReal.ofReal |transverseDerivative b z| ≤
      ENNReal.ofReal J * d.wasteDensity tile z := by
    have fj := (le_add_of_nonneg_left (norm_nonneg _)).trans (deriv _ tile hd d r z)
    have dir := (fderiv ℝ b z).le_opNorm ((1, 0) : Point)
    have fin : d.wasteDensity tile z ≠ ⊤ := localWaste_ne_top _ _ _
    rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul hJ.le]
    apply ENNReal.ofReal_le_ofReal
    simpa only [transverseDerivative, Prod.norm_mk, norm_one, norm_zero,
      max_eq_left zero_le_one, mul_one, Real.norm_eq_abs] using dir.trans (by simpa using fj)
  have jtotal := lintegral_mono (μ := (volume : Measure Point)) jcost
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, d.lintegral_wasteDensity,
    P.volume_pinwheelCompletion_uncovered ha, ← ENNReal.ofReal_toReal (diskArea_ne_top _),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hJ.le] at jtotal
  apply jtotal.trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [A]
  nlinarith only [P.waste_nonneg ha ha]

/-- In each transport direction a set of incoming labels of measure
`O(E + Y / √ε)` suffices to discard all trajectories that enter a large
tile or have large distortion. The velocity saturation is at `2 √ε`. -/
theorem exists_gridPhase_lowAngle_trajectories :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 < ε → ε ≤ η →
      ∀ (P : Packing (Fin n) a a) (d : TransportDirection),
      let tile := P.pinwheelCompletion
      let τ := Real.sqrt ε
      ∃ (s : ℝ) (F : TransverseFlow (d.velocity tile (2 * τ)) s) (L : Set ℝ),
        s < -10 ∧ MeasurableSet L ∧
        (∀ t ≤ s, ∀ l, averagedInclination tile (d.physical (l, t)) = 0) ∧
        volume Lᶜ ≤ ENNReal.ofReal (C * (P.waste + AboveInt.nonSlitWaste P ε / τ)) ∧
        ∀ l ∈ L, ∀ t, (1 / 2 ≤ F.jacobian t l ∧ F.jacobian t l ≤ 2) ∧
          ∀ i, d.physical (F.position t l, t) ∈ (tile i).closedTile → (tile i).inclination < τ := by
  obtain ⟨B, η, hB, hη, grad⟩ := exists_gridPhaseGate_gradient_bound
  obtain ⟨J, hJ, variation⟩ := exists_gridVelocity_variation
  let h := orientationKernelHeight / 16
  have hh : 0 < h := div_pos orientationKernelHeight_pos (by norm_num)
  let C := 2 * J + 4 * (B / h) + 1
  refine ⟨C, min η (1 / 256), by dsimp [C]; positivity, lt_min hη (by norm_num), ?_⟩
  intro n a ε ha he het P d tile τ
  have ht : 0 < τ := Real.sqrt_pos_of_pos he
  have sq : τ ^ 2 = ε := Real.sq_sqrt he.le
  have small : τ ≤ 1 / 16 := by nlinarith [het.trans (min_le_right ..)]
  have hd := P.pinwheelCompletion_disjoint ha ha
  let r := 2 * τ
  have hr : 0 < r := mul_pos (by norm_num) ht
  let b := d.velocity tile r
  let gate := gridPhaseGate tile ε h
  let g := gate ∘ d.physical
  have hb : ContDiff ℝ 1 b := (d.contDiff_velocity tile hd r).of_le (by simp)
  have cg : ContDiff ℝ 1 gate := (saturationBump.contDiff.comp
    ((contDiff_gridPhaseSpeed tile hd ht.le).div_const (h * ε))).of_le (by simp)
  obtain ⟨s, hs, init, ⟨F⟩⟩ := d.exists_flow tile hd (isCompact_Icc.prod isCompact_Icc)
    P.pinwheelCompletion_tilted r (-10)
  obtain ⟨L, mL, cost, good⟩ := observable_labels F hb
    (cg.comp d.physical.toContinuousLinearEquiv.contDiff) (fun z =>
      (d.norm_velocity_le tile hr z).trans (by dsimp only [r]; linarith))
  refine ⟨s, F, L, hs, mL, init, ?_, ?_⟩
  · have jtotal := variation ha P d r
    obtain ⟨ig, gbound⟩ := grad ha he (het.trans (min_le_left ..)) hh P
    have cap : (∫⁻ z, ‖fderiv ℝ g z‖ₑ) ≤
        ENNReal.ofReal (B / h * (P.waste + AboveInt.nonSlitWaste P ε / τ)) := by
      have eqv (z : Point) : ‖fderiv ℝ g z‖ₑ = ‖fderiv ℝ gate (d.physical z)‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, d.norm_fderiv_physical (cg.differentiable one_ne_zero)]
      simp_rw [eqv]
      rw [d.lintegral_physical (fun p => ‖fderiv ℝ gate p‖ₑ)]
      simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ fun _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal gbound
    apply cost.trans ((add_le_add (mul_le_mul_right jtotal 2) (mul_le_mul_right cap 4)).trans ?_)
    have hE := P.waste_nonneg ha ha
    have hY : 0 ≤ AboveInt.nonSlitWaste P ε := ENNReal.toReal_nonneg
    let A := AboveInt.nonSlitWaste P ε / τ
    have hA : 0 ≤ A := div_nonneg hY ht.le
    calc
      _ = ENNReal.ofReal (2 * (J * P.waste) +
          4 * (B / h * (P.waste + A))) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num [A]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        change _ ≤ C * (P.waste + A)
        dsimp only [C]
        have pos : 0 ≤ J * A := by positivity
        nlinarith only [hE, hA, pos])
  · intro l hl t
    obtain ⟨jac, stay⟩ := good l hl t
    refine ⟨jac, fun i hi => ?_⟩
    have start := gridPhaseSpeed_mem tile hd ht.le (d.physical (l, s))
    rw [init s le_rfl l, mul_zero] at start
    have zero : gridPhaseSpeed tile τ (d.physical (l, s)) = 0 := le_antisymm start.2 start.1
    have one : g (l, s) = 1 := by
      dsimp only [g, gate, gridPhaseGate, Function.comp_apply]
      rw [zero, zero_div]; exact saturationBump.one_of_mem_closedBall (by simp [saturationBump])
    change |g (F.position t l, t) - g (l, s)| ≤ 1 / 2 at stay
    rw [one] at stay
    apply inclination_lt_sqrt_of_gridPhaseGate_ne_zero tile hd he
      ((het.trans (min_le_right ..)).trans (by norm_num)) i _ hi
    change g (F.position t l, t) ≠ 0
    linarith [(abs_le.mp stay).1]

/-- Accuracy of the saturated velocity on every tile below the transport scale. -/
theorem exists_gridPhaseSlope_error :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {τ : ℝ}, 0 < τ → τ ≤ slopeCutoffAngle → ∀ i p, p ∈ (tile i).closedTile →
        (tile i).inclination ≤ τ →
        |transportSlope tile (2 * τ) p - Real.tan (tile i).signedAngle| ≤
          C * (localWaste (⋃ k, (tile k).closedTile)ᶜ 10 p).toReal := by
  obtain ⟨C, hC, slope⟩ := exists_averagedSlope_tan_bound.{0}
  refine ⟨C, hC, ?_⟩
  intro ι tile hd τ ht hτ i p hp hα
  have θ : |(tile i).signedAngle| ≤ τ := (tile i).abs_signedAngle.trans_le hα
  have cos : 1 / 2 ≤ Real.cos (tile i).signedAngle := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (tile i).signedAngle]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    unfold slopeCutoffAngle at hτ
    linarith
  have tangent : |Real.tan (tile i).signedAngle| ≤ 2 * τ := by
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos (by linarith : 0 < Real.cos _),
      div_le_iff₀ (by linarith)]
    have sin := (Real.abs_sin_le_abs (x := (tile i).signedAngle)).trans θ
    nlinarith only [sin, mul_le_mul_of_nonneg_right cos ht.le]
  exact (abs_smoothSaturation_sub_le (by positivity) tangent).trans
    (slope ι tile hd i p hp (hα.trans hτ))

/-- Discarding all lateral contacts has the same order of cost as the
low-inclination restriction. The remaining trajectories support the tile phase
continuously across every edge they meet. -/
theorem exists_gridPhase_surviving_labels :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 < ε → ε ≤ η →
      ∀ (P : Packing (Fin n) a a) (d : TransportDirection),
      let tile := P.pinwheelCompletion
      let τ := Real.sqrt ε
      ∃ (s : ℝ) (F : TransverseFlow (d.velocity tile (2 * τ)) s) (G : Set ℝ),
        s < -10 ∧ MeasurableSet G ∧ G ⊆ F.survivingLabels d tile 1 ∧
        (∀ t ≤ s, ∀ l, averagedInclination tile (d.physical (l, t)) = 0) ∧
        volume Gᶜ ≤ ENNReal.ofReal (C * (P.waste + AboveInt.nonSlitWaste P ε / τ)) ∧
        ∀ l ∈ G, ∀ t, (1 / 2 ≤ F.jacobian t l ∧ F.jacobian t l ≤ 2) ∧
          ∀ i, d.physical (F.position t l, t) ∈ (tile i).closedTile → (tile i).inclination < τ := by
  obtain ⟨A, η, hA, hη, flows⟩ := exists_gridPhase_lowAngle_trajectories
  obtain ⟨B, hB, slope⟩ := exists_gridPhaseSlope_error
  let D := 2 * B * (diskArea 12).toReal
  let C := A + (diskArea 10).toReal + 2 * D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C, min η (1 / 256), by dsimp [C]; positivity, lt_min hη (by norm_num), ?_⟩
  intro n a ε ha he hes P d tile τ
  have ht : 0 < τ := Real.sqrt_pos_of_pos he
  have sq : τ ^ 2 = ε := Real.sq_sqrt he.le
  have hsmall : τ ≤ slopeCutoffAngle := by
    have hs : τ ≤ 1 / 16 := by nlinarith [hes.trans (min_le_right ..)]
    unfold slopeCutoffAngle
    linarith [Real.two_le_pi]
  obtain ⟨s, F, L, hs, mL, inc, loss, good⟩ := flows ha he (hes.trans (min_le_left ..)) P d
  let r := 2 * τ
  let b := d.velocity tile r
  let R (u : ℝ) := F.sideLabels (d.sectionTile ∘ tile) u
  let K := F.lowCostLabels (d.wasteDensity tile) 1
  let G := L ∩ F.survivingLabels d tile 1
  have hd := P.pinwheelCompletion_disjoint ha ha
  have hb : ContDiff ℝ 1 b := (d.contDiff_velocity tile hd r).of_le (by simp)
  have mG := mL.inter (F.measurableSet_survivingLabels hb d tile 1)
  have vol := P.volume_pinwheelCompletion_uncovered ha
  have E := P.waste_nonneg ha ha
  have Y : 0 ≤ AboveInt.nonSlitWaste P ε / τ := div_nonneg ENNReal.toReal_nonneg ht.le
  have edge (u : ℝ) (hu : u ∈ Icc (-(1 / 2)) (1 / 2)) :
      volume (R u ∩ L) ≤ ENNReal.ofReal (D * P.waste) := by
    have normal (z : Point) (hz : F.label z ∈ L) :
        ∀ i, d.physical z ∈ (tile i).closedTile → (tile i).inclination < τ := by
      simpa only [F.position_label, Prod.mk.eta] using (good (F.label z) hz z.2).2
    apply (F.volume_sideLabels_inter_le hd mL (fun z hz => (good _ hz z.2).1.1) hB.le
      (fun i z hz hp => slope tile hd ht hsmall i _ hp (normal z hz i hp).le)
      u hu).trans_eq
    rw [vol, ← ENNReal.ofReal_toReal (diskArea_ne_top _),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [D]; ring
  have kcost : volume Kᶜ ≤ ENNReal.ofReal ((diskArea 10).toReal * P.waste) := by
    apply (F.volume_compl_lowCostLabels_le hb (d.measurable_wasteDensity tile) zero_lt_one).trans_eq
    rw [d.lintegral_wasteDensity, vol, ENNReal.ofReal_one, div_one,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (diskArea_ne_top _)]
  have sub : Gᶜ ⊆ (Lᶜ ∪ Kᶜ) ∪ ((R (-(1 / 2)) ∩ L) ∪ (R (1 / 2) ∩ L)) := by
    intro l hl
    by_cases l₁ : l ∈ L
    · by_cases l₂ : l ∈ K
      · by_cases l₃ : l ∈ R (-(1 / 2)) ∪ R (1 / 2)
        · exact Or.inr (l₃.elim (fun h => Or.inl ⟨h, l₁⟩) (fun h => Or.inr ⟨h, l₁⟩))
        · exact (hl ⟨l₁, l₂, l₃⟩).elim
      · exact Or.inl (Or.inr l₂)
    · exact Or.inl (Or.inl l₁)
  refine ⟨s, F, G, hs, mG, inter_subset_right, inc, ?_, fun l hl => good l hl.1⟩
  apply (measure_mono sub).trans ((measure_union_le ..).trans ((add_le_add
    ((measure_union_le ..).trans (add_le_add loss kcost))
    ((measure_union_le ..).trans (add_le_add (edge _ ⟨le_rfl, by norm_num⟩)
      (edge _ ⟨by norm_num, le_rfl⟩)))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [C]
  nlinarith only [mul_nonneg (ENNReal.toReal_nonneg (a := diskArea 10)) Y, mul_nonneg hD Y]

end SquarePacking.WastedSpace
