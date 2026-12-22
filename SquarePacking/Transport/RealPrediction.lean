module

public import SquarePacking.Transport.BandPrediction

/-! # Simultaneous phase prediction in a real rectangle -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking

universe u

/-- A separate envelope for the energy on each section can improve
the loss from stopped trajectories. The original T/R bound is available
without supplying such an envelope. -/
theorem exists_pinwheel_directional_prediction_with_loss :
    ∃ C K δ : ℝ, 0 < C ∧ 0 < K ∧ 0 < δ ∧ ∀ (ι : Type u) [Fintype ι] {a b : ℝ}
      (P : Packing ι a b), 0 ≤ a → 0 ≤ b → ∀ (T R : ℝ), 0 < P.waste → 0 ≤ T → 0 < R →
      R / P.waste ≤ δ → ∀ q : ℝ, 0 ≤ q → P.angularEnergy ≤ q * P.waste ^ 2 →
      ∀ {u : ℝ}, 0 < u → u ≤ K * (R / P.waste) → ∀ d : TransportDirection,
      ∀ Z : ℝ, T / R ≤ Z ∨ (T / P.waste ≤ Z ∧
        ∃ Y : ℝ → ℝ≥0∞, Measurable Y ∧ (∫⁻ y, Y y) ≤ ENNReal.ofReal (R * Z) ∧
          ∀ p : Point, ENNReal.ofReal (P.smallAngleDensity (T / P.waste) (d.physical p)) ≤ Y p.2) →
      let r := K * (R / P.waste)
      let B := P.tiltBand u r * r ^ 2
      P.DirectionalPhasePrediction P.pinwheelCompletion C K T R d
        (q * (R ^ 2 / P.waste ^ 2) + T / P.waste * (B / P.waste)) u Z := by
  obtain ⟨K, δ, B, hK, hδ, hB, hv, hc, flow⟩ := exists_edgeAvoiding_flow.{u}
  obtain ⟨A, hA, phase⟩ := exists_pinwheel_band_prediction.{u}
  obtain ⟨D, hD, row⟩ := exists_pinwheel_section_density_bound.{u}
  obtain ⟨O, hO, outside⟩ := exists_pinwheel_outside_label_energy.{u}
  let C := (D + 1) * B.toReal + O + A * K + 16 * Real.pi * D
  refine ⟨C, K, min δ 1, by dsimp [C]; positivity, hK, lt_min hδ zero_lt_one, ?_⟩
  intro ι _ a b P ha hb T R hE hT hR hδR q hq energy u hu hur d Z budget r' M
  let tile := P.pinwheelCompletion
  unfold Packing.DirectionalPhasePrediction
  intro E r
  let τ := R / E
  let t := T / E
  let L := E ^ 2
  let W := d.width a b
  let ρ (p : Point) := ENNReal.ofReal (P.smallAngleDensity t (d.physical p))
  let μ (p : Point) := ENNReal.ofReal (P.normalizedDensity T p)
  have hτ : 0 < τ := div_pos hR hE
  have ht : 0 ≤ t := div_nonneg hT hE.le
  have hτδ : τ ≤ δ := hδR.trans (min_le_left ..)
  have hr : 0 < r := mul_pos hK hτ
  have hRE : R ≤ E := by simpa using (div_le_iff₀ hE).mp (hδR.trans (min_le_right ..))
  have hτsmall := mul_le_mul_of_nonneg_left hτδ hK.le
  have hd := P.pinwheelCompletion_disjoint ha hb
  have vol := P.volume_pinwheelCompletion_uncovered ha
  obtain ⟨s, F, H, _, hbsec⟩ := flow _ tile hd _ (isCompact_Icc.prod isCompact_Icc)
    P.pinwheelCompletion_tilted d τ hτ hτδ
  let U := F.survivingLabels d tile τ
  let S := U ∩ Icc 0 W
  let G := F.label ⁻¹' S
  let z := d.scaledSection L
  let V := z ⁻¹' G
  let e (p : Point) := ‖d.phase tile p - gridPhase (F.predictedLift (d.secantRate tile u) p)‖ₑ
  have cv : ContDiff ℝ 1 (d.velocity tile r) := (d.contDiff_velocity tile hd r).of_le (by simp)
  have cl : Continuous F.label := continuous_iff_continuousAt.mpr
    fun p => (F.hasFDerivAt_label cv p).continuousAt
  have cg : ContDiff ℝ 1 (d.secantRate tile u) :=
    (((contDiff_transportSecant tile hd hu (by
      have vel : 2 * (K * τ) ≤ 1 / 2 := by linarith
      change u ≤ K * τ at hur
      linarith [Real.two_le_pi])
      ).comp d.physical.toContinuousLinearEquiv.contDiff).neg.div_const 2).of_le (by simp)
  have me : Measurable e := ((d.measurable_phase tile hd).sub (continuous_gridPhase.comp
    (continuous_iff_continuousAt.mpr fun p =>
      (F.hasFDerivAt_predictedLift cv cg p).continuousAt)).measurable).eNorm
  have mρ : Measurable ρ := ((P.measurable_smallAngleDensity t).comp
    d.physical.continuous.measurable).ennreal_ofReal
  have mU := F.measurableSet_survivingLabels cv d tile τ
  have mS : MeasurableSet S := mU.inter measurableSet_Icc
  have mG : MeasurableSet G := mS.preimage cl.measurable
  obtain ⟨Y, mY, hY, hrow⟩ := row ι P ha hb ht d
  have mass : (∫⁻ p, ρ p) ≤ ENNReal.ofReal (q * E ^ 2) := by
    have hi : Integrable (P.smallAngleDensity t) := P.integrable_weightDensity _
    rw [show (∫⁻ p, ρ p) = _ from d.lintegral_physical (fun p =>
      ENNReal.ofReal (P.smallAngleDensity t p)), ← ofReal_integral_eq_lintegral_ofReal
      hi (ae_of_all _ (P.smallAngleDensity_nonneg t)),
      P.integral_smallAngleDensity]
    exact ENNReal.ofReal_le_ofReal ((P.smallAngleEnergy_le _).trans energy)
  have area : (∫⁻ p, P.bandCost u r p) = ENNReal.ofReal (E + M) :=
    P.lintegral_bandCost ha hb u r
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have good := H.weighted_prediction_of_density hd mS inter_subset_left mρ me mY hrow
    (P.measurable_bandCost u r)
    (err := ENNReal.ofReal (A * K * τ ^ 2)) (fun l hl y =>
      phase P ha hb H hK hτ (by linarith) (hτsmall.trans (hc.trans (by
        unfold slopeCutoffAngle; linarith [Real.pi_pos]))) hu hur hl.1 hl.2 y)
  rw [area] at good
  have hsec (y : ℝ) : volume ((fun x => (x, y)) ⁻¹' (F.label ⁻¹' U)ᶜ) ≤
      ENNReal.ofReal (B.toReal * E / τ) := by
    rw [preimage_compl, F.preimage_labels_section, ← image_compl_eq (F.bijective y),
      ENNReal.ofReal_div_of_pos hτ, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hB]
    simpa only [tile, vol] using hbsec y
  have htr : T / E ≤ Z := budget.elim
    (fun h => (div_le_div_of_nonneg_left hT hR hRE).trans h) And.left
  have zp : 0 ≤ Z := ht.trans htr
  have env : ∃ Y' : ℝ → ℝ≥0∞, Measurable Y' ∧
      (∫⁻ y, Y' y) ≤ ENNReal.ofReal ((D + 1) * (R * Z)) ∧ ∀ p, ρ p ≤ Y' p.2 := by
    rcases budget with normal | ⟨_, Y', m, cost, cover⟩
    · refine ⟨Y, mY, hY.trans (ENNReal.ofReal_le_ofReal ?_), hrow⟩
      have le := (div_le_iff₀' hR).mp normal
      rw [show t * (D * E) = D * T by dsimp only [t, E]; field_simp]
      linarith [mul_le_mul_of_nonneg_left le hD.le]
    · exact ⟨Y', m, cost.trans (ENNReal.ofReal_le_ofReal
        (le_mul_of_one_le_left (by positivity) (by linarith))), cover⟩
  obtain ⟨V', mV', cost, cover⟩ := env
  have bad := weighted_sections_le (mU.preimage cl.measurable).compl mρ
    (measurable_const (a := (1 : ℝ≥0∞))) mV' cover (fun y => by simpa using hsec y)
  simp only [mul_one] at bad
  refine ⟨s, F, V, ⟨H.exterior_time, H.exterior_inclination⟩,
    mG.preimage (d.measurable_scaledSection L), ?_, ?_⟩
  · have h₁ : (∫⁻ p in (z ⁻¹' (F.label ⁻¹' U))ᶜ, μ p) ≤
        ENNReal.ofReal (((D + 1) * B.toReal) * Z) := by
      have sc := P.lintegral_normalizedDensity_section hE T d
        (mU.preimage cl.measurable).compl (fun _ => 1)
      simp only [preimage_compl, mul_one] at sc
      apply sc.le.trans ((mul_le_mul_right (bad.trans (mul_le_mul_left cost _)) _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (D + 1) * (R * Z)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (P.waste ^ 2)⁻¹)]
      congr 1
      dsimp only [τ, E]
      field_simp
    have h₂ := outside ι P ha hb hE hT d r s F
    change (∫⁻ p in ((z ⁻¹' (F.label ⁻¹' U)) ∩ (z ⁻¹' (F.label ⁻¹' Icc 0 W)))ᶜ, μ p) ≤ _
    rw [compl_inter]
    apply (lintegral_union_le μ _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((D + 1) * B.toReal + O) * Z := by
        rw [add_mul _ O]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htr hO.le)
      _ ≤ _ := by gcongr; dsimp [C]; linarith [show 0 ≤ A * K by positivity,
          show 0 ≤ 16 * Real.pi * D by positivity]
  · change (∫⁻ p in V, μ p * e (z p)) ≤ _
    apply (P.lintegral_normalizedDensity_section hE T d mG e).le.trans
    apply (mul_le_mul_right (good.trans (add_le_add (mul_le_mul_left mass _)
      (mul_le_mul_left hY _))) _).trans
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ q * E ^ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ t * (D * E)),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (P.waste ^ 2)⁻¹)]
    apply ENNReal.ofReal_le_ofReal
    have b₀ : 0 ≤ (D + 1) * B.toReal := by positivity
    have b₁ : 0 ≤ A * K := by positivity
    have b₂ : 0 ≤ 16 * Real.pi * D := by positivity
    have hn : A * K ≤ C := by dsimp [C]; linarith
    have hd' : 16 * Real.pi * D ≤ C := by dsimp [C]; linarith
    calc
      _ = (A * K) * (q * (R ^ 2 / E ^ 2)) + (16 * Real.pi * D) *
          (T / E * (M / E) + T / E) := by
        dsimp only [τ, t, E]; field_simp; ring
      _ ≤ C * (q * (R ^ 2 / E ^ 2)) + C * (T / E * (M / E) + T / E) := by gcongr
      _ = _ := by ring

/-- The incoming-label loss is absorbed by the stopped-flow loss when the
physical stopping parameter is at most one. The phase error on the other
labels has the same order as for integer sides. -/
theorem exists_pinwheel_directional_prediction_at_scales :
    ∃ C K δ : ℝ, 0 < C ∧ 0 < K ∧ 0 < δ ∧ ∀ (ι : Type u) [Fintype ι] {a b : ℝ}
      (P : Packing ι a b), 0 ≤ a → 0 ≤ b → ∀ (T R : ℝ), 0 < P.waste → 0 ≤ T → 0 < R →
      R / P.waste ≤ δ → ∀ q : ℝ, 0 ≤ q → P.angularEnergy ≤ q * P.waste ^ 2 →
      ∀ {u : ℝ}, 0 < u → u ≤ K * (R / P.waste) → ∀ d : TransportDirection,
      let r := K * (R / P.waste)
      let B := P.tiltBand u r * r ^ 2
      P.DirectionalPhasePrediction P.pinwheelCompletion C K T R d
        (q * (R ^ 2 / P.waste ^ 2) + T / P.waste * (B / P.waste)) u := by
  obtain ⟨C, K, δ, hC, hK, hδ, pred⟩ := exists_pinwheel_directional_prediction_with_loss.{u}
  exact ⟨C, K, δ, hC, hK, hδ, fun ι _ {_ _} P ha hb T R hE hT hR hr q hq h {_} hu le d =>
    pred ι P ha hb T R hE hT hR hr q hq h hu le d _ (Or.inl le_rfl)⟩

/-- Matching cutoffs leave the intervening inclination band empty. -/
theorem exists_pinwheel_directional_prediction_of_energy :
    ∃ C K δ : ℝ, 0 < C ∧ 0 < K ∧ 0 < δ ∧ ∀ (ι : Type u) [Fintype ι] {a b : ℝ}
      (P : Packing ι a b), 0 ≤ a → 0 ≤ b → ∀ (T R : ℝ), 0 < P.waste → 0 ≤ T → 0 < R →
      R / P.waste ≤ δ → ∀ q : ℝ, 0 ≤ q → P.angularEnergy ≤ q * P.waste ^ 2 →
      ∀ d : TransportDirection,
      P.DirectionalPhasePrediction P.pinwheelCompletion C K T R d (q * (R ^ 2 / P.waste ^ 2)) := by
  obtain ⟨C,K,δ,hC,hK,hδ,pred⟩ := exists_pinwheel_directional_prediction_at_scales.{u}
  refine ⟨C,K,δ,hC,hK,hδ,?_⟩
  intro ι _ a b P ha hb T R he ht hr hd q hq energy d
  simpa using pred ι P ha hb T R he ht hr hd q hq energy
    (mul_pos hK (div_pos hr he)) le_rfl d

/-- The original estimate follows by substituting the coarse angular energy bound. -/
theorem exists_pinwheel_directional_prediction :
    ∃ C K δ : ℝ, 0 < C ∧ 0 < K ∧ 0 < δ ∧ ∀ (ι : Type u) [Fintype ι] {a b : ℝ}
      (P : Packing ι a b), 0 ≤ a → 0 ≤ b → ∀ (T R : ℝ), 0 < P.waste → 0 ≤ T → 0 < R →
      R / P.waste ≤ δ → ∀ d : TransportDirection,
      P.DirectionalPhasePrediction P.pinwheelCompletion C K T R d := by
  obtain ⟨C,K,δ,hC,hK,hδ,bound⟩ := exists_pinwheel_directional_prediction_of_energy.{u}
  obtain ⟨N,hN,energy⟩ := exists_realPacking_angularEnergy_bound.{u}
  refine ⟨C * (1+N),K,δ,by positivity,hK,hδ,?_⟩
  intro ι _ a b P ha hb T R he ht hr hd d
  obtain ⟨s,F,G,ext,mg,bad,good⟩ := bound ι P ha hb T R he ht hr hd N hN.le
    (energy ι P ha hb) d
  refine ⟨s,F,G,ext,mg,bad.trans (ENNReal.ofReal_le_ofReal ?_),
    good.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · linarith only [show 0 ≤ C * (R ^ 2 / P.waste ^ 2) by positivity,
      show 0 ≤ C * N * (T / P.waste) by positivity]

/-- Both physical flows have controlled weighted phase error on a single
macroscopic set, uniformly over the real side lengths. -/
theorem exists_pinwheel_simultaneous_prediction :
    ∃ C K δ : ℝ, 0 < C ∧ 0 < K ∧ 0 < δ ∧ ∀ (ι : Type u) [Fintype ι] {a b : ℝ}
      (P : Packing ι a b), 0 ≤ a → 0 ≤ b → ∀ (T R : ℝ), 0 < P.waste → 0 ≤ T → 0 < R →
      R / P.waste ≤ δ →
      P.SimultaneousPhasePrediction P.pinwheelCompletion C K T R := by
  obtain ⟨A, K, δ, hA, hK, hδ, bound⟩ := exists_pinwheel_directional_prediction.{u}
  refine ⟨2 * A, K, δ, by positivity, hK, hδ, ?_⟩
  intro ι _ a b P ha hb T R hE hT hR hδR
  exact P.simultaneous_of_directional hA hE hT hR (bound ι P ha hb T R hE hT hR hδR)

end SquarePacking
