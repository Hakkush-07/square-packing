module

public import SquarePacking.WastedSpace.GridThreshold.SmoothedMixed
public import SquarePacking.Fourier.RescaledModeCost

/-! # Inclination-weighted derivatives of the smoothed diagonal test

On the selected tile interiors the inclination is bounded both by the
cutoff and by the maximum inclination on the whole section. These two
bounds control the forward and transverse derivatives, respectively.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace

open Fourier

private theorem truncated_le_section {ι : Type*} (tile : ι → UnitSquare)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (axis : Point → ℝ) (p : Point) :
    truncatedInclination tile 1 Λ p ≤ 2 * Λ ∧
      truncatedInclination tile 1 Λ p ≤ lineInclination tile axis (axis p) := by
  simp only [truncatedInclination, one_pow, one_smul]
  by_cases h : ∃ i, p ∈ (tile i).openTile
  · obtain ⟨i, hi⟩ := h
    rw [tileField_of_mem tile hd _ hi]
    split
    · exact ⟨by assumption, inclination_le_lineInclination tile axis
        ((tile i).openTile_subset_closedTile hi)⟩
    · exact ⟨by positivity, lineInclination_nonneg ..⟩
  · rw [tileField_of_outside tile _ (not_exists.mp h)]
    exact ⟨by positivity, lineInclination_nonneg ..⟩

private theorem weighted_lift_convolutions {n : ℕ} {a ε B L Λ : ℝ}
    (P : Packing (Fin n) a a) (ha : 0 ≤ a) (hΛ : 0 ≤ Λ)
    (s : TransportDirection → ℝ)
    (F : (d : TransportDirection) →
      TransverseFlow (d.velocity P.pinwheelCompletion (2 * Real.sqrt ε)) (s d))
    (d : TransportDirection) (k : Point → ℝ≥0∞) (mk : Measurable k)
    (transverse : let u := (F d).predictedLift (gridPhaseRate d P.pinwheelCompletion (Real.sqrt ε))
     ∀ y, (∫⁻ x, ENNReal.ofReal |transverseDerivative u (x, y)|) ≤ ENNReal.ofReal B)
    (forward : let u := (F d).predictedLift (gridPhaseRate d P.pinwheelCompletion (Real.sqrt ε))
     (∫⁻ p, ENNReal.ofReal |fderiv ℝ u p (0, 1)|) ≤ ENNReal.ofReal L)
    {J : ℝ} (lines : ∀ d : TransportDirection,
      let β := lineInclination P.pinwheelCompletion (fun p => (d.physical.symm p).2)
      Integrable β ∧ (∫ y, β y) ≤ J) :
    let tile := P.pinwheelCompletion
    let a := gridPhysicalLift tile (Real.sqrt ε) F d
    let w (p : Point) := ENNReal.ofReal (truncatedInclination tile 1 Λ p)
    let q (v p : Point) := ENNReal.ofReal |fderiv ℝ a p v|
    let W (v : Point) := ∫⁻ p, w p * lconvolution k (q v) volume p
    W (d.physical (0, 1)) ≤ ENNReal.ofReal (2 * Λ * L) * (∫⁻ p, k p) ∧
      W (d.physical (1, 0)) ≤ ENNReal.ofReal (J * B) * (∫⁻ p, k p) := by
  intro tile A w q W
  let axis := fun p : Point => (d.physical.symm p).2
  let β := lineInclination tile axis
  have hd := P.pinwheelCompletion_disjoint ha ha
  have ht := Real.sqrt_nonneg ε
  have ca := gridPhysicalLift_smooth tile hd ht F d
  have mq (v : Point) : Measurable (q v) :=
    ((ca.continuous_fderiv (by simp)).clm_apply continuous_const).abs.measurable.ennreal_ofReal
  have md := gridPhysicalLift_directional tile hd ht F d
  have eval (v p : Point) : q (d.physical v) (d.physical p) =
      ENNReal.ofReal |fderiv ℝ ((F d).predictedLift (gridPhaseRate d tile (Real.sqrt ε))) p v| := by
    simp only [q, A, md, d.physical.symm_apply_apply]
  have cap (p : Point) : w p ≤ ENNReal.ofReal (2 * Λ) :=
    ENNReal.ofReal_le_ofReal (truncated_le_section tile hd hΛ axis p).1
  constructor
  · apply (lintegral_mono fun p => mul_le_mul_left (cap p) _).trans
    rw [lintegral_const_mul _ (measurable_lconvolution volume mk (mq _)),
      lconvolution_mass mk (mq _), ← d.lintegral_physical (q (d.physical (0, 1)))]
    simp_rw [eval]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Λ), mul_right_comm, mul_assoc]
    gcongr
  · have mβ : Measurable β := measurable_lineInclination tile hd
      (ha := continuous_snd.comp d.physical.symm.continuous)
    have hw (p : Point) : w (d.physical p) ≤ ENNReal.ofReal (β p.2) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [β, axis, d.physical.symm_apply_apply] using
        (truncated_le_section tile hd hΛ axis (d.physical p)).2
    have row (y : ℝ) : (∫⁻ x : ℝ, q (d.physical (1, 0)) (d.physical (x, y))) ≤
        ENNReal.ofReal B := by simpa only [eval, transverseDerivative] using transverse y
    have mass : (∫⁻ y, ENNReal.ofReal (β y)) ≤ ENNReal.ofReal J := by
      rw [← ofReal_integral_eq_lintegral_ofReal (lines d).1 (ae_of_all _ fun y =>
        lineInclination_nonneg tile axis y)]
      exact ENNReal.ofReal_le_ofReal (lines d).2
    apply (d.section_product_le mβ.ennreal_ofReal (measurable_lconvolution volume mk (mq _))
      hw (lconvolution_line_le d mk (mq _) row)).trans
    have hJ : 0 ≤ J := (integral_nonneg fun y => lineInclination_nonneg tile axis y).trans
      (lines d).2
    rw [ENNReal.ofReal_mul hJ, mul_right_comm _ (ENNReal.ofReal B), mul_assoc]
    exact mul_le_mul_left mass _

/-- The same estimate applies with any integrable smoothing kernel, including
the first derivatives of the mollifier used for pure second derivatives. -/
theorem exists_gridInverseMode_weighted_derivatives {R : ℝ} (hR : 0 < R) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 < ε → ε ≤ η →
      ∀ (P : Packing (Fin n) a a) (s : TransportDirection → ℝ)
        (F : (d : TransportDirection) →
          TransverseFlow (d.velocity P.pinwheelCompletion (2 * Real.sqrt ε)) (s d))
        (k : Point → ℂ), Measurable k →
        let tile := P.pinwheelCompletion
        let u := gridInverseMode tile (Real.sqrt ε) F
        let w (p : Point) := ENNReal.ofReal (truncatedInclination tile 1 (R * ε / 2) p)
        let J (v : Point) := ∫⁻ p, w p * ‖spatialConvolution (directional v u) k p‖ₑ
        let W := ε * P.waste ^ 2 + Real.sqrt ε * P.waste * AboveInt.nonSlitWaste P ε
        ∀ v : Point, v = (1, 0) ∨ v = (0, 1) →
          J v ≤ ENNReal.ofReal (C * W) * (∫⁻ p, ‖k p‖ₑ) := by
  obtain ⟨B, η, hB, hη, lift⟩ := exists_gridPhaseLift_derivative_bounds
  obtain ⟨A, hA, lines⟩ := exists_lineInclination_budget.{0}
  let c := 2 * Real.pi
  let C := c * (3 * R * B + A * B)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C, min η 1, by dsimp [C]; positivity, lt_min hη zero_lt_one, ?_⟩
  intro n a ε ha he hes P s F k mk tile u w J W
  let E := P.waste
  let Y := AboveInt.nonSlitWaste P ε
  let τ := Real.sqrt ε
  let D := ε * E + τ * Y
  let Λ := R * ε / 2
  let K := fun p => ‖k p‖ₑ
  let I := ∫⁻ p, K p
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have hd := P.pinwheelCompletion_disjoint ha ha
  have ht : 0 ≤ τ := Real.sqrt_nonneg ε
  have ht₁ : τ ≤ 1 := by nlinarith [Real.sq_sqrt he.le, hes.trans (min_le_right ..)]
  have hE := P.waste_nonneg ha ha
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := add_nonneg (mul_nonneg he.le hE) (mul_nonneg ht hY)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have dE : D ≤ 2 * E := by
    have h := (mul_le_mul_of_nonneg_left (nonSlitWaste_le_waste P ha ε) ht).trans
      (mul_le_of_le_one_left hE ht₁)
    dsimp only [D]
    linarith only [h, mul_le_of_le_one_left hE (hes.trans (min_le_right ..))]
  have dec : E * D = W := by dsimp [W, D, E, Y, τ]; ring
  obtain ⟨row, forward, _⟩ := lift ha he (hes.trans (min_le_left ..)) P s F
  have budget (d : TransportDirection) :
      let β := lineInclination tile (fun p : Point => (d.physical.symm p).2)
      Integrable β ∧ (∫ y, β y) ≤ A * E := by
    let axis := fun p : Point => (d.physical.symm p).2
    let β := lineInclination tile axis
    have vol := P.volume_pinwheelCompletion_uncovered ha
    have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top vol.le
    obtain ⟨ix, iy, total⟩ := lines _ tile hd _ (isCompact_Icc.prod isCompact_Icc)
      P.pinwheelCompletion_tilted fin
    rw [vol, ENNReal.toReal_ofReal hE] at total
    change Integrable β ∧ (∫ y, β y) ≤ A * E
    cases d with
    | vertical => exact ⟨iy, (le_add_of_nonneg_left (integral_nonneg fun _ =>
        lineInclination_nonneg ..)).trans total⟩
    | horizontal => exact ⟨ix, (le_add_of_nonneg_right (integral_nonneg fun _ =>
        lineInclination_nonneg ..)).trans total⟩
  let q (d : TransportDirection) (v p : Point) :=
    ENNReal.ofReal |fderiv ℝ (gridPhysicalLift tile τ F d) p v|
  let N (d : TransportDirection) (v : Point) := ∫⁻ p, w p * lconvolution K (q d v) volume p
  have estimates (d : TransportDirection) :=
    weighted_lift_convolutions P ha hΛ s F d K mk.eNorm (row d) (forward d) budget
  have own : 2 * Λ * (B * (E ^ 2 + E * D)) ≤ 3 * R * B * W := by
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dE hE)
      (mul_nonneg (mul_nonneg hR.le he.le) hB.le)
    dsimp only [Λ]
    have rest : 0 ≤ (3 * R * B) * (τ * E * Y) := by positivity
    change _ ≤ 3 * R * B * (ε * E ^ 2 + τ * E * Y)
    nlinarith only [b, rest]
  have trans : A * E * (B * D) = A * B * W := by rw [← dec]; ring
  have mw : Measurable w := by
    simp only [w, truncatedInclination, one_pow, one_smul]
    exact (measurable_tileField tile hd _).ennreal_ofReal
  have mq (d : TransportDirection) (v : Point) : Measurable (q d v) :=
    (((gridPhysicalLift_smooth tile hd ht F d).continuous_fderiv (by simp)).clm_apply
      continuous_const).abs.measurable.ennreal_ofReal
  have bound (v : Point) : J v ≤ ENNReal.ofReal c * N .horizontal v +
      ENNReal.ofReal c * N .vertical v := by
    apply weighted_convolution_majorant mk mw (mq _ _) (mq _ _)
      _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    intro p
    simpa (disch := positivity) only [c, u, q, ENNReal.ofReal_add, ENNReal.ofReal_mul,
      ofReal_norm] using ENNReal.ofReal_le_ofReal (gridInverseMode_derivative_le tile hd ht F v p)
  have ofwd (d : TransportDirection) : N d (d.physical (0, 1)) ≤
      ENNReal.ofReal (3 * R * B * W) * I :=
    (estimates d).1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal own) _)
  have operp (d : TransportDirection) : N d (d.physical (1, 0)) ≤
      ENNReal.ofReal (A * B * W) * I := by
    rw [← trans]
    exact (estimates d).2
  have combine {i j a b : ℝ≥0∞} (hi : i ≤ a * I) (hj : j ≤ b * I) :
      ENNReal.ofReal c * i + ENNReal.ofReal c * j ≤
        ENNReal.ofReal c * (a + b) * I :=
    (add_le_add (mul_le_mul_right hi _) (mul_le_mul_right hj _)).trans_eq (by ring)
  intro v hv
  apply (bound v).trans
  have finish : ENNReal.ofReal c *
      (ENNReal.ofReal (3 * R * B * W) + ENNReal.ofReal (A * B * W)) = ENNReal.ofReal (C * W) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc.le]
    congr 1
    dsimp only [C]
    ring
  rcases hv with rfl | rfl
  · exact (combine (ofwd .horizontal) (operp .vertical)).trans_eq (by rw [finish])
  · exact (combine (operp .horizontal) (ofwd .vertical)).trans_eq (by rw [add_comm, finish])

private theorem tile_derivative_sum_le {n : ℕ} {a Λ : ℝ} (P : Packing (Fin n) a a)
    (ha : 0 ≤ a) {ψ : Point → ℂ} (cs : ContDiff ℝ 2 ψ)
    (b : Fin n → ℝ) (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1)
    (cut : ∀ i, 2 * Λ < (P.tile i).inclination → b i = 0) :
    ENNReal.ofReal (∑ i, b i *
      ∫ p in (P.tile i).closedTile, tileDerivativeError 1 1 (P.tile i).inclination ψ p) ≤
      ∫⁻ p, ENNReal.ofReal (tileDerivativeError 1 1
        (truncatedInclination P.pinwheelCompletion 1 Λ p) ψ p) := by
  let tile := P.pinwheelCompletion
  let t := truncatedInclination tile 1 Λ
  let cost := fun h => tileDerivativeError 1 1 h ψ
  have hd := P.pinwheelCompletion_disjoint ha ha
  have pos (i : Fin n) (p : Point) : 0 ≤ cost (P.tile i).inclination p :=
    tileDerivativeError_nonneg zero_le_one zero_le_one (P.tile i).inclination_nonneg _ _
  have intpos (i : Fin n) : 0 ≤ ∫ p in (P.tile i).closedTile, cost (P.tile i).inclination p :=
    integral_nonneg (pos i)
  have per (i : Fin n) : ENNReal.ofReal (b i *
      ∫ p in (P.tile i).closedTile, cost (P.tile i).inclination p) ≤
      ∫⁻ p in (P.tile i).openTile, ENNReal.ofReal (cost (t p) p) := by
    by_cases small : (P.tile i).inclination ≤ 2 * Λ
    · apply (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (intpos i) (hb i).2)).trans
      rw [ofReal_integral_eq_lintegral_ofReal ((continuous_tileDerivativeError _ _ _ cs
        ).continuousOn.integrableOn_compact (P.tile i).isCompact_closedTile) (ae_of_all _ (pos i)),
        Measure.restrict_congr_set (P.tile i).closedTile_ae_eq_openTile]
      apply le_of_eq
      apply setLIntegral_congr_fun (P.tile i).isOpen_openTile.measurableSet
      intro p hp
      have h : t p = (P.tile i).inclination := by
        simp only [t, truncatedInclination, one_pow, one_smul]
        rw [tileField_of_mem tile hd _ (i := Sum.inl i) hp]
        exact ite_eq_left small
      exact congrArg (fun z => ENNReal.ofReal (cost z p)) h.symm
    · simp [cut i (lt_of_not_ge small)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hb i).1 (intpos i))]
  apply (Finset.sum_le_sum fun i _ => per i).trans
  rw [← lintegral_biUnion_finset (fun i _ j _ hij => P.disjoint hij)
      (fun i _ => (P.tile i).isOpen_openTile.measurableSet)]
  exact setLIntegral_le_lintegral _ _

/-- Full derivative cost of the prescribed grid phase, including all original
tiles and the unweighted mixed derivative on the whole plane. -/
theorem exists_gridSmoothedPhase_derivative_bound {K : ℝ} (hK : 0 < K) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 < ε → ε ≤ η →
      ∀ (P : Packing (Fin n) a a) (s : TransportDirection → ℝ)
        (F : (d : TransportDirection) →
          TransverseFlow (d.velocity P.pinwheelCompletion (2 * Real.sqrt ε)) (s d)),
        let ψ := gridSmoothedPhase P.pinwheelCompletion ε F
        let mixed := fun p => ‖directional (0, 1) (directional (1, 0) ψ) p‖
        Integrable mixed ∧ 24 * (∫ p, mixed p) + (∑ i, gridCutoff K ε (P.tile i) *
          ∫ p in (P.tile i).closedTile, tileDerivativeError 1 1 (P.tile i).inclination ψ p) ≤
          C * (ε * P.waste ^ 2 + Real.sqrt ε * P.waste * AboveInt.nonSlitWaste P ε) := by
  let R := 2 * K + AboveInt.slitThresholdConst
  have hR : 0 < R := by dsimp [R, AboveInt.slitThresholdConst]; positivity
  obtain ⟨B, η₁, hB, h₁, weighted⟩ := exists_gridInverseMode_weighted_derivatives hR
  obtain ⟨M, η₂, hM, h₂, mixedBound⟩ := exists_gridSmoothedPhase_mixed_bound
  obtain ⟨L, hL, kernel⟩ := mollifier_norms
  let C := 96 * B + 41 * M + 32 * B * L
  refine ⟨C, min (min η₁ η₂) (min 1 (1 / R)), by dsimp [C]; positivity,
    lt_min (lt_min h₁ h₂) (lt_min zero_lt_one (one_div_pos.mpr hR)), ?_⟩
  intro n a ε ha he hes P s F ψ mixed
  let W := ε * P.waste ^ 2 + Real.sqrt ε * P.waste * AboveInt.nonSlitWaste P ε
  let tile := P.pinwheelCompletion
  let τ := Real.sqrt ε
  let u := gridInverseMode tile τ F
  let k := fun p => (spatialMollifier (1 / ε) p : ℂ)
  let Λ := R * ε / 2
  let w (p : Point) := ENNReal.ofReal (truncatedInclination tile 1 Λ p)
  let J (v : Point → ℂ) := ∫⁻ p, w p * ‖v p‖ₑ
  let x : Point := (1, 0)
  let y : Point := (0, 1)
  have hd := P.pinwheelCompletion_disjoint ha ha
  have ht := Real.sqrt_nonneg ε
  have hE := P.waste_nonneg ha ha
  have hY : 0 ≤ AboveInt.nonSlitWaste P ε := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have small : ε ≤ 1 := hes.trans ((min_le_right ..).trans (min_le_left ..))
  have cap : Λ ≤ 1 := by
    have h := (le_div_iff₀ hR).mp (hes.trans ((min_le_right ..).trans (min_le_right ..)))
    dsimp only [Λ]
    linarith
  obtain ⟨im, bound⟩ :=
    mixedBound ha he (hes.trans ((min_le_left ..).trans (min_le_right ..))) P s F
  have mW : (∫ p, mixed p) ≤ M * W := bound.trans (by
    dsimp [W]
    nlinarith only [mul_nonneg hM.le (mul_nonneg (mul_nonneg ht hE) hY)])
  have mN : (∫⁻ p, ‖directional y (directional x ψ) p‖ₑ) ≤ ENNReal.ofReal (M * W) := by
    have h := ENNReal.ofReal_le_ofReal mW
    rw [ofReal_integral_eq_lintegral_ofReal im (ae_of_all _ fun p => norm_nonneg _)] at h
    simpa only [ofReal_norm] using h
  have hh := one_div_pos.mpr he
  have ck : ContDiff ℝ ∞ k := Complex.ofRealCLM.contDiff.comp (contDiff_spatialMollifier _)
  have sk : HasCompactSupport k := (compact_spatialMollifier hh).comp_left
    (g := Complex.ofReal) (by simp)
  have cu := gridInverseMode_smooth tile hd ht F
  have cu₁ : ContDiff ℝ 1 u := cu.of_le (by simp)
  have ck₁ : ContDiff ℝ 1 k := ck.of_le (by simp)
  have eqn : ψ = spatialConvolution u k := gridSmoothedPhase_eq_convolution tile hd ε F
  have cs : ContDiff ℝ 2 ψ := eqn ▸ sk.contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ) cu.continuous.locallyIntegrable (ck.of_le (by simp))
  have first (v : Point) : directional v ψ = spatialConvolution (directional v u) k := by
    rw [eqn, directional_convolve_kernel v cu.continuous ck₁ sk,
      transfer_convolution_derivative v cu₁ ck₁ sk]
  have second (v : Point) : directional v (directional v ψ) =
      spatialConvolution (directional v u) (directional v k) := by
    rw [first v, directional_convolve_kernel v (continuous_directional v cu₁) ck₁ sk]
  have grad := weighted ha he (hes.trans ((min_le_left ..).trans (min_le_left ..))) P s F
  obtain ⟨mass, kx, ky⟩ := kernel hh
  have j₁ (v : Point) (hv : v = x ∨ v = y) : J (directional v ψ) ≤ ENNReal.ofReal (B * W) := by
    rw [first]
    exact ((grad k ck.continuous.measurable v hv).trans (mul_le_mul_right mass _)).trans_eq
      (mul_one _)
  have j₂ (v : Point) (hv : v = x ∨ v = y) :
      J (directional v (directional v ψ)) ≤ ENNReal.ofReal (B * W * L) := by
    have dk : (∫⁻ p, ‖directional v k p‖ₑ) ≤ ENNReal.ofReal L := by
      have h : L / (1 / ε) ≤ L := by
        simpa [div_eq_mul_inv] using mul_le_of_le_one_right hL small
      apply le_trans _ (ENNReal.ofReal_le_ofReal h)
      rcases hv with rfl | rfl
      · exact kx
      · exact ky
    rw [second, ENNReal.ofReal_mul (mul_nonneg hB.le hW)]
    exact (grad _ (continuous_directional v ck₁).measurable v hv).trans (mul_le_mul_right dk _)
  let T := ∫⁻ p, ENNReal.ofReal (tileDerivativeError 1 1 (truncatedInclination tile 1 Λ p) ψ p)
  have mT : T ≤ ENNReal.ofReal (16 : ℝ) * J (directional x ψ) +
      ENNReal.ofReal (32 * Λ) * J (directional y ψ) +
      ENNReal.ofReal (16 : ℝ) * J (directional y ψ) +
      ENNReal.ofReal (32 * Λ) * J (directional x ψ) +
      ENNReal.ofReal (17 : ℝ) * (∫⁻ p, ‖directional y (directional x ψ) p‖ₑ) +
      ENNReal.ofReal (16 : ℝ) * (J (directional x (directional x ψ)) +
        J (directional y (directional y ψ))) := by
    have h := physical_mode_cost tile hd (E := 1) zero_lt_one hΛ zero_lt_one zero_lt_one cs
    dsimp only at h
    simp only [one_pow, inv_one, one_smul, mul_one, div_one] at h
    exact (le_add_of_nonneg_left zero_le).trans h
  have tBound : T ≤ ENNReal.ofReal ((96 * B + 17 * M + 32 * B * L) * W) := by
    apply mT.trans
    apply (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_right (j₁ x (Or.inl rfl)) (ENNReal.ofReal (16 : ℝ)))
      (mul_le_mul_right (j₁ y (Or.inr rfl)) (ENNReal.ofReal (32 * Λ))))
      (mul_le_mul_right (j₁ y (Or.inr rfl)) _))
      (mul_le_mul_right (j₁ x (Or.inl rfl)) _)) (mul_le_mul_right mN _))
      (mul_le_mul_right (add_le_add (j₂ x (Or.inl rfl)) (j₂ y (Or.inr rfl))) _)).trans
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_le_mul_of_nonneg_right cap (mul_nonneg hB.le hW)]
  have sum := tile_derivative_sum_le (Λ := Λ) P ha cs (fun i => gridCutoff K ε (P.tile i))
    (fun i => gridCutoff_mem ..) (fun i hi => gridCutoff_zero hK he _ (by
      change 2 * (R * ε / 2) < _ at hi
      linarith only [hi]))
  have realSum := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (sum.trans tBound)
  refine ⟨im, ?_⟩
  dsimp only [C]
  linarith only [mW, realSum]

end SquarePacking.WastedSpace
