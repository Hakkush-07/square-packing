module

public import SquarePacking.WastedSpace.TailProfiles.Loss
public import SquarePacking.WastedSpace.TailProfiles.Paths
public import SquarePacking.Fourier.DiagonalRigidity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Predicting the two phases on the selected tiles -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TailProfiles

open Real

theorem phase_prediction :
    ∃ C K δ : ℝ, 0 < C ∧ 0 < K ∧ 0 < δ ∧ ∀ {a : ℝ} {n : ℕ} (P : Packing (Fin n) a a),
      1 ≤ a → 1 ≤ P.waste → ∀ {s : ℝ}, 0 < s → s ≤ 1 / 16 → √s ≤ δ →
      let tile := P.pinwheelCompletion
      let w := K * √s
      2 * w ≤ 1 / 2 ∧ ∀ d : TransportDirection,
      ∃ (t₀ : ℝ) (F : TransverseFlow (d.velocity tile w) t₀), d.ExteriorSection tile t₀ ∧
        (∫⁻ q, ‖d.component q.2 - F.scaledPackingPhase d tile s (P.waste ^ 2) q.1‖ₑ ∂mask P s) ≤
          ENNReal.ofReal (C * loss P s) := by
  obtain ⟨K, δ, B, hK, hδ, hB, hv, hc, flow⟩ := exists_edgeAvoiding_flow.{0}
  obtain ⟨A, hA, phase⟩ := exists_pinwheel_band_prediction.{0}
  obtain ⟨D, hD, row⟩ := exists_pinwheel_section_density_bound.{0}
  obtain ⟨O, hO, outside⟩ := exists_pinwheel_outside_label_energy.{0}
  obtain ⟨b, bp, stop⟩ := path_filter
  obtain ⟨M, mp, proj⟩ := projections
  obtain ⟨N, np, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  obtain ⟨X, xp, η, ηp, small⟩ := exists_diagonal_energy_bound
  let C₁ := 4 * M * B.toReal + (4 / b + 4 * M * (K * (diskArea 10).toReal)) + 4 * O
  let C₂ := 4 * X * (A * K) + 64 * Real.pi * D
  let C := 8 * Real.pi * N + C₂ + 2 * C₁
  have cp : 0 < C₁ := by unfold C₁; positivity
  have cp' : 0 < C₂ := by unfold C₂; positivity
  refine ⟨C, K, min δ (min K (η / 2)), by unfold C; positivity, hK, by positivity, ?_⟩
  intro a n P ha₁ he u hu hu₁ hm tile r
  have ha := zero_le_one.trans ha₁
  have ap := zero_lt_one.trans_le ha₁
  let E := P.waste
  let τ := √u
  let T := E * (2 * u) ^ 2
  let t := T / E
  let L := E ^ 2
  have hτ : 0 < τ := by unfold τ; positivity
  have hE : 0 < E := zero_lt_one.trans_le he
  have hT : 0 ≤ T := by unfold T; positivity
  have ht : 0 ≤ t := div_nonneg hT hE.le
  have tt : t = (2 * u) ^ 2 := by unfold t T; field_simp
  have hτδ : τ ≤ δ := hm.trans (min_le_left ..)
  have hτK : τ ≤ K := (hm.trans (min_le_right ..)).trans (min_le_left ..)
  have hτη : τ ≤ η / 2 := (hm.trans (min_le_right ..)).trans (min_le_right ..)
  have hτsmall := mul_le_mul_of_nonneg_left hτδ hK.le
  have hr : 0 < r := mul_pos hK hτ
  have cap : 2 * (K * τ) ≤ 1 / 2 := by linarith
  have sqτ : τ ^ 2 = u := sq_sqrt hu.le
  have hur : u ≤ K * τ := by nlinarith
  have su : u ≤ 1 := by linarith
  have st : 2 * u ≤ η := by nlinarith
  have le : 2 * u ^ 2 ≤ T / P.waste := by change _ ≤ t; rw [tt]; nlinarith
  have cut : T / P.waste ≤ slopeCutoffAngle := by
    change t ≤ _
    rw [tt, slopeCutoffAngle]
    nlinarith [pi_gt_three]
  let J := loss P u
  obtain ⟨_, _, _, _, jp, sj, _, _⟩ := costs P hE hu su
  refine ⟨cap, ?_⟩
  intro d
  let W := d.width a a
  let ρ (p : Point) := ENNReal.ofReal (P.smallAngleDensity t (d.physical p))
  let μ (p : Point) := ENNReal.ofReal (P.spreadDensity (weights P u) p)
  have hd := P.pinwheelCompletion_disjoint ha ha
  have vol := P.volume_pinwheelCompletion_uncovered ha
  obtain ⟨s, F, H, _, hbsec⟩ := flow _ tile hd _ (isCompact_Icc.prod isCompact_Icc)
    P.pinwheelCompletion_tilted d τ hτ hτδ
  let U := F.survivingLabels d tile τ
  obtain ⟨U', mU', sec', along⟩ := stop P ha hu (by linarith) H hK.le hr cap
  let S := (U ∩ U') ∩ Icc 0 W
  let G := F.label ⁻¹' S
  let z := d.scaledSection L
  let V := z ⁻¹' G
  let e (p : Point) := ‖d.phase tile p - gridPhase (F.predictedLift (d.secantRate tile u) p)‖ₑ
  have cv : ContDiff ℝ 1 (d.velocity tile r) := (d.contDiff_velocity tile hd r).of_le (by simp)
  have cl : Continuous F.label := continuous_iff_continuousAt.mpr
    fun p => (F.hasFDerivAt_label cv p).continuousAt
  have cg : ContDiff ℝ 1 (d.secantRate tile u) :=
    (((contDiff_transportSecant tile hd hu (by linarith [pi_gt_three])
      ).comp d.physical.toContinuousLinearEquiv.contDiff).neg.div_const 2).of_le (by simp)
  have me : Measurable e := ((d.measurable_phase tile hd).sub (continuous_gridPhase.comp
    (continuous_iff_continuousAt.mpr fun p =>
      (F.hasFDerivAt_predictedLift cv cg p).continuousAt)).measurable).eNorm
  have mρ : Measurable ρ := ((P.measurable_smallAngleDensity t).comp
    d.physical.continuous.measurable).ennreal_ofReal
  have mU := F.measurableSet_survivingLabels cv d tile τ
  have mS : MeasurableSet S := (mU.inter mU').inter measurableSet_Icc
  have mG : MeasurableSet G := mS.preimage cl.measurable
  obtain ⟨Y, mY, hY, hrow⟩ := row _ P ha ha ht d
  let X' := X * (1 + E / (2 * u) ^ 2 + 2 * u * E ^ 2)
  have xp' : 0 < X' := by unfold X'; positivity
  have mass : (∫⁻ p, ρ p) ≤ ENNReal.ofReal X' := by
    have hi : Integrable (P.smallAngleDensity t) := P.integrable_weightDensity _
    rw [show (∫⁻ p, ρ p) = _ from d.lintegral_physical (fun p =>
      ENNReal.ofReal (P.smallAngleDensity t p)), ← ofReal_integral_eq_lintegral_ofReal
      hi (ae_of_all _ (P.smallAngleDensity_nonneg t)),
      P.integral_smallAngleDensity]
    rw [tt]
    exact ENNReal.ofReal_le_ofReal (small ap ap P (by positivity) st)
  have area : (∫⁻ p, gapIndicator tile p) = ENNReal.ofReal E := by
    rw [gapIndicator, lintegral_indicator
      (MeasurableSet.iUnion fun i => (tile i).isClosed_closedTile.measurableSet).compl]
    simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ] using vol
  have good := H.weighted_prediction_on_labels hd mS (fun _ h => h.1.1) mρ me mY hrow
    (err := ENNReal.ofReal (A * K * τ ^ 2)) (fun l hl y => by
      have est := phase P ha ha H hK hτ cap (hτsmall.trans (hc.trans (by
        unfold slopeCutoffAngle; linarith [Real.pi_pos]))) hu hur hl.1.1 hl.2 y
      simp only [along l hl.1.1 hl.1.2] at est
      exact est)
  rw [area] at good
  have hsec (y : ℝ) : volume ((fun x => (x, y)) ⁻¹' (F.label ⁻¹' U)ᶜ) ≤
      ENNReal.ofReal (B.toReal * E / τ) := by
    rw [preimage_compl, F.preimage_labels_section, ← image_compl_eq (F.bijective y),
      ENNReal.ofReal_div_of_pos hτ, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hB]
    simpa only [tile, vol] using hbsec y
  have proj' : projection P u ≤ M * E := by
    simpa using proj P ha {u} (by simp [Separated]) (by simpa using hu)
  obtain ⟨eb, eb'⟩ := exclusion_cost P hE hu su mp bp ENNReal.toReal_nonneg
    (show 0 ≤ K * (diskArea 10).toReal by positivity) proj' (B := B.toReal)
  have bad : (∫⁻ p in Vᶜ, μ p) ≤ ENNReal.ofReal (C₁ * J) := by
    have one := excluded P ha hE hu d (mU.preimage cl.measurable).compl hsec
    have two := excluded P ha hE hu d (mU'.preimage cl.measurable).compl sec'
    simp only [preimage_compl] at one two
    simp only [mul_assoc K] at eb'
    have out := outside _ P ha ha hE hT d r s F
    have out' := (lintegral_mono (spread_le P hu le)).trans out
    dsimp only [V, G, S]
    rw [preimage_inter, preimage_inter, preimage_inter, preimage_inter, compl_inter, compl_inter]
    apply (lintegral_union_le μ _ _).trans
    apply (add_le_add ((lintegral_union_le μ _ _).trans (add_le_add
      (one.trans (ENNReal.ofReal_le_ofReal eb))
      (two.trans (ENNReal.ofReal_le_ofReal eb')))) out').trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change _ + O * t ≤ _
    unfold C₁ J
    rw [tt]
    linarith only [mul_le_mul_of_nonneg_left sj hO.le]
  have inside : (∫⁻ p in V, ENNReal.ofReal (P.normalizedDensity T p) * e (z p)) ≤
      ENNReal.ofReal (C₂ * J) := by
    apply (P.lintegral_normalizedDensity_section hE T d mG e).le.trans
    apply (mul_le_mul_right (good.trans (add_le_add (mul_le_mul_left mass _)
      (mul_le_mul_left hY _))) _).trans
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ X'),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ t * (D * E)),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (P.waste ^ 2)⁻¹)]
    apply ENNReal.ofReal_le_ofReal
    have ratio := mass_cost P he hu su xp
    calc
      _ = (X' * u / E ^ 2) * (A * K) + 64 * Real.pi * D * u ^ 2 := by
        rw [sqτ, tt]
        have ep : 0 < P.waste := hE
        unfold E
        field_simp
        ring
      _ ≤ 4 * X * J * (A * K) + 64 * Real.pi * D * J := by gcongr
      _ = _ := by unfold C₂; ring
  have total : (∫⁻ p, ENNReal.ofReal (P.normalizedDensity T p)) ≤ ENNReal.ofReal N := by
    rw [P.lintegral_normalizedDensity T hE]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sq_pos_of_pos hE)).mpr
      ((P.smallAngleEnergy_le _).trans (coarse _ P ha ha)))
  refine ⟨s, F, ⟨H.exterior_time, H.exterior_inclination⟩, ?_⟩
  have mz := F.measurable_scaledPackingPhase d tile hd hu (by linarith [pi_gt_three]) L
  apply (P.weighted_centerPhase_error (P.realCompletion ha ha) d (spread_le P hu le) ht cut mz
    (fun _ => norm_gridPhase _)
    (mG.preimage (d.measurable_scaledSection L)) bad inside total).trans
  have jpos : 0 < J := jp
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi * (T / P.waste)),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change 2 * Real.pi * t * N + C₂ * J + 2 * (C₁ * J) ≤ C * J
  rw [tt]
  unfold C J
  linarith only [mul_le_mul_of_nonneg_left sj (show 0 ≤ Real.pi * N by positivity)]

end SquarePacking.WastedSpace.TailProfiles
