module

public import SquarePacking.WastedSpace.GridThreshold.PhaseDerivatives
public import SquarePacking.Fourier.PhaseTranslation

/-! # Translating the predicted phases before smoothing

The angular energy density has a line envelope of mass proportional to the
cutoff times the waste. This controls every shift in the support of the
mollifier of radius one over the slit width.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace

private theorem center_error {n : ℕ} {a t : ℝ} (P : Packing (Fin n) a a) (ha : 0 ≤ a)
    (d : TransportDirection) (cut : t ≤ slopeCutoffAngle) (p : Point) :
    let w := ENNReal.ofReal (P.smallAngleDensity t (d.physical p))
    w * ‖d.component (P.centerPhase (d.physical p)) - d.phase P.pinwheelCompletion p‖ₑ ≤
      ENNReal.ofReal (2 * Real.pi * t) * w := by
  intro w
  by_cases h : ∃ i, d.physical p ∈ (P.tile i).openTile
  · obtain ⟨i, hi⟩ := h
    by_cases ang : (P.tile i).inclination ≤ t
    · have b := d.centerPhase_error_of_completion P (P.realCompletion ha ha) hi (ang.trans cut)
      rw [d.physical.symm_apply_apply] at b
      have cost := b.trans (mul_le_mul_of_nonneg_left ang (by positivity))
      rw [mul_comm, ← ofReal_norm]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal cost) w
    · simp [w, Packing.smallAngleDensity, P.weightDensity_of_mem _ hi, ang]
  · simp [w, Packing.smallAngleDensity, P.weightDensity_of_outside _ (not_exists.mp h)]

private theorem shifted_center_cost {R ε τ E Y N J A B : ℝ}
    (hR : 0 ≤ R) (he : 0 < ε) (he₁ : ε ≤ 1) (ht : 0 < τ) (sq : τ ^ 2 = ε)
    (hE : 0 ≤ E) (hY : 0 ≤ Y) (hN : 0 ≤ N) (hB : 0 ≤ B) :
    let D := ε * E + τ * Y
    let t := R * ε
    2 * Real.pi * t * (N * E ^ 2) + t * (J * E) * (A * (E + Y / τ)) +
      2 * Real.pi * (t * (J * E) * ((1 / ε) * (B * D)) +
        t ^ 2 * ((1 / ε) * (B * (E ^ 2 + E * D)))) ≤
      (2 * Real.pi * R * N + R * J * A + 2 * Real.pi * (R * J * B + 2 * R ^ 2 * B)) *
        (ε * E ^ 2 + τ * E * Y) := by
  intro D t
  let W := ε * E ^ 2 + τ * E * Y
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have ew : ε * E ^ 2 ≤ W := le_add_of_nonneg_right (by positivity)
  have ED : E * D = W := by dsimp only [D, W]; ring
  have two : ε * (E ^ 2 + E * D) ≤ 2 * W := by
    rw [mul_add, ED]
    linarith only [ew, mul_le_of_le_one_left hW he₁]
  have second : t * (J * E) * (A * (E + Y / τ)) = R * J * A * W := by
    dsimp only [t, W]; rw [← sq]; field_simp
  have d : t * (J * E) * (1 / ε * (B * D)) = R * J * B * W := by
    dsimp only [t]; rw [← ED]; field_simp
  have e : t ^ 2 * (1 / ε * (B * (E ^ 2 + E * D))) =
      R ^ 2 * B * (ε * (E ^ 2 + E * D)) := by dsimp only [t]; field_simp
  rw [second, d, e]
  change _ ≤ _ * W
  have g := mul_le_mul_of_nonneg_left two (show 0 ≤ 2 * Real.pi * R ^ 2 * B by positivity)
  have c := mul_le_mul_of_nonneg_left ew (show 0 ≤ 2 * Real.pi * R * N by positivity)
  dsimp only [t]
  nlinarith only [g, c]

/-- On the original board, the two predicted phases have the required angular-energy-weighted
centre error uniformly under translations of up to one over the slit width in both coordinates. -/
theorem exists_gridPhase_shifted_centers (R : ℝ) (hR : 0 < R) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {a ε : ℝ}, 0 ≤ a → 0 < ε → ε ≤ η →
      ∀ P : Packing (Fin n) a a,
      let tile := P.pinwheelCompletion
      let τ := Real.sqrt ε
      ∃ (s : TransportDirection → ℝ)
        (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * τ)) (s d)),
        (∀ d, s d < -10 ∧ ∀ t ≤ s d, ∀ l, averagedInclination tile (d.physical (l, t)) = 0) ∧
        ∀ (d : TransportDirection) (v : Point), |v.1| ≤ 1 / ε → |v.2| ≤ 1 / ε →
          (∫⁻ p in rect a a, ENNReal.ofReal (P.smallAngleDensity (R * ε) (d.physical p)) *
            ‖d.component (P.centerPhase (d.physical p)) -
              gridPhase ((F d).predictedLift (gridPhaseRate d tile τ) (p + v))‖ₑ) ≤
          ENNReal.ofReal (C * (ε * P.waste ^ 2 + τ * P.waste * AboveInt.nonSlitWaste P ε)) := by
  obtain ⟨A, η₁, hA, h₁, predict⟩ := exists_gridPhase_section_prediction
  obtain ⟨B, η₂, hB, h₂, deriv⟩ := exists_gridPhaseLift_derivative_bounds
  obtain ⟨J, hJ, row⟩ := exists_pinwheel_section_density_bound.{0}
  obtain ⟨N, hN, energy⟩ := exists_realPacking_angularEnergy_bound.{0}
  let C := 2 * Real.pi * R * N + R * J * A + 2 * Real.pi * (R * J * B + 2 * R ^ 2 * B)
  refine ⟨C, min (min η₁ η₂) (min 1 (slopeCutoffAngle / R)), by dsimp [C]; positivity,
    lt_min (lt_min h₁ h₂) (lt_min zero_lt_one (div_pos slopeCutoffAngle_pos hR)), ?_⟩
  intro n a ε ha he hes P tile τ
  have p₁ := hes.trans ((min_le_left ..).trans (min_le_left ..))
  have p₂ := hes.trans ((min_le_left ..).trans (min_le_right ..))
  choose s F hs hinit sec using fun d => predict ha he p₁ P d
  refine ⟨s, F, fun d => ⟨hs d, hinit d⟩, ?_⟩
  intro d v vx vy
  let E := P.waste
  let Y := AboveInt.nonSlitWaste P ε
  let D := ε * E + τ * Y
  let t := R * ε
  let ρ (p : Point) := ENNReal.ofReal (P.smallAngleDensity t (d.physical p))
  let actual (p : Point) := d.component (P.centerPhase (d.physical p))
  let z := d.phase tile
  let Z (p : Point) := gridPhase ((F d).predictedLift (gridPhaseRate d tile τ) p)
  have hE := P.waste_nonneg ha ha
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  have ht : 0 ≤ t := (mul_pos hR he).le
  have rt : 0 < τ := Real.sqrt_pos_of_pos he
  have hD : 0 ≤ D := add_nonneg (mul_nonneg he.le hE) (mul_nonneg rt.le hY)
  have cut : t ≤ slopeCutoffAngle := by
    change R * ε ≤ slopeCutoffAngle
    rw [mul_comm]
    exact (le_div_iff₀ hR).mp (hes.trans ((min_le_right ..).trans (min_le_right ..)))
  have hd := P.pinwheelCompletion_disjoint ha ha
  have cb : ContDiff ℝ 1 (d.velocity tile (2 * τ)) :=
    (d.contDiff_velocity tile hd _).of_le (by simp)
  have cr : ContDiff ℝ 1 (gridPhaseRate d tile τ) := (contDiff_gridPhaseRate d tile hd rt.le).of_le
    (by simp)
  obtain ⟨V, own, _⟩ := deriv ha he p₂ P s F
  have mρ : Measurable ρ := ((P.measurable_smallAngleDensity t).comp
    d.physical.continuous.measurable).ennreal_ofReal
  have mZ : Measurable Z := continuous_gridPhase.measurable.comp
    (continuous_iff_continuousAt.mpr fun p => ((F d).hasFDerivAt_predictedLift cb cr p).continuousAt
      ).measurable
  have mz := d.measurable_phase tile hd
  have densityInt : Integrable (P.smallAngleDensity t) := P.integrable_weightDensity _
  have mass : (∫⁻ p, ρ p) ≤ ENNReal.ofReal (N * E ^ 2) := by
    rw [show (∫⁻ p, ρ p) = _ from d.lintegral_physical (fun p =>
      ENNReal.ofReal (P.smallAngleDensity t p)),
      ← ofReal_integral_eq_lintegral_ofReal densityInt
        (ae_of_all _ (P.smallAngleDensity_nonneg t)), P.integral_smallAngleDensity]
    exact ENNReal.ofReal_le_ofReal ((P.smallAngleEnergy_le t).trans (energy _ P ha ha))
  obtain ⟨β, mβ, size, envelope⟩ := row _ P ha ha ht d
  have main : (∫⁻ p in rect a a, ρ p * ‖z p - Z p‖ₑ) ≤
      ENNReal.ofReal (t * (J * E)) * ENNReal.ofReal (A * (E + Y / τ)) := by
    apply (weighted_sections_le (measurableSet_Icc.prod measurableSet_Icc) mρ (mz.sub mZ).eNorm
      mβ envelope ?_).trans (mul_le_mul_left size _)
    intro y
    change (∫⁻ x in (fun x => (x, y)) ⁻¹' rect a a, ‖z (x, y) - Z (x, y)‖ₑ) ≤ _
    by_cases hy : 0 ≤ y
    · exact (lintegral_mono_set (show (fun x => (x, y)) ⁻¹' rect a a ⊆ Icc 0 a from
        fun _ h => h.1)).trans (sec d y hy)
    · have empty : (fun x => (x, y)) ⁻¹' rect a a = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h => hy h.2.1
      rw [empty]; simp
  have translate := (F d).weighted_phase_translation_of_variation cb cr mβ
    (fun p => ENNReal.ofReal_le_ofReal (P.smallAngleDensity_le t (d.physical p)))
    envelope (V d) (own d) v
  have shift : (∫⁻ p in rect a a, ρ p * ‖Z (p + v) - Z p‖ₑ) ≤ ENNReal.ofReal (2 * Real.pi) *
      (ENNReal.ofReal (t * (J * E)) * (ENNReal.ofReal (1 / ε) * ENNReal.ofReal (B * D)) +
        ENNReal.ofReal (t ^ 2) *
          (ENNReal.ofReal (1 / ε) * ENNReal.ofReal (B * (E ^ 2 + E * D)))) := by
    apply (setLIntegral_le_lintegral ..).trans (translate.trans ?_)
    gcongr
  let b₁ (p : Point) := ENNReal.ofReal (2 * Real.pi * t) * ρ p
  let b₂ (p : Point) := ρ p * ‖z p - Z p‖ₑ
  have mb₁ : Measurable b₁ := measurable_const.mul mρ
  have mb₂ : Measurable b₂ := mρ.mul (mz.sub mZ).eNorm
  have center : (∫⁻ p in rect a a, b₁ p) ≤
      ENNReal.ofReal (2 * Real.pi * t) * ENNReal.ofReal (N * E ^ 2) := by
    apply (setLIntegral_le_lintegral ..).trans
    rw [show (∫⁻ p, b₁ p) = _ from lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right mass _
  have pt (p : Point) : ρ p * ‖actual p - Z (p + v)‖ₑ ≤
      (b₁ p + b₂ p) + ρ p * ‖Z (p + v) - Z p‖ₑ := by
    have e := norm_sub_le_norm_sub_add_norm_sub (actual p) (z p) (Z (p + v))
    have f := norm_sub_le_norm_sub_add_norm_sub (z p) (Z p) (Z (p + v))
    rw [norm_sub_rev (Z p)] at f
    have tri := ENNReal.ofReal_le_ofReal (show ‖actual p - Z (p + v)‖ ≤
      (‖actual p - z p‖ + ‖z p - Z p‖) + ‖Z (p + v) - Z p‖ by linarith only [e, f])
    rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _),
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at tri
    simp only [ofReal_norm] at tri
    apply (mul_le_mul_right tri (ρ p)).trans
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add (center_error P ha d cut p) le_rfl) le_rfl
  apply (lintegral_mono pt).trans
  have mb : Measurable (fun p => b₁ p + b₂ p) := mb₁.add mb₂
  rw [lintegral_add_left mb, lintegral_add_left mb₁]
  apply (add_le_add (add_le_add center main) shift).trans
  dsimp only [C]
  repeat first
    | rw [← ENNReal.ofReal_mul (by positivity)]
    | rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (shifted_center_cost hR.le he
    (hes.trans ((min_le_right ..).trans (min_le_left ..))) rt (Real.sq_sqrt he.le)
    hE hY hN.le hB.le)

end SquarePacking.WastedSpace
