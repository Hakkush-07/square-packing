module

public import SquarePacking.Fourier.PackingMoments

/-! # The diagonal character detects small inclinations

The positive cutoff measure is supported on inclinations at most twice the
cutoff. If its two center phases agree with the transported phases in mean,
its mass is bounded by the modulus of the single translated (1,1) moment
plus the two phase errors.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking

theorem Packing.cutoffPhaseMeasure_le_small {ι : Type*} [Fintype ι] {a b : ℝ}
    (P : Packing ι a b) {Λ T : ℝ} (hΛ : 0 < Λ) (hT : 2 * Λ ≤ T / P.waste) :
    P.cutoffPhaseMeasure Λ ≤ P.smallPhaseMeasure T := by
  apply P.phaseEnergyMeasure_mono
  intro i
  dsimp only
  split
  · exact mul_le_of_le_one_right (sq_nonneg _) saturationBump.le_one
  · rename_i hi
    have hz : saturationBump ((P.tile i).inclination / Λ) = 0 := by
      apply saturationBump.zero_of_le_dist
      rw [Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg (P.tile i).inclination_nonneg hΛ.le),
        le_div_iff₀ hΛ]
      exact hT.trans (le_of_not_ge hi)
    simp [hz]

namespace Fourier

/-- The error in the product of two unit phase ratios is bounded by the two phase errors. -/
theorem diagonal_phase_error {z w u v : ℂ} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) :
    ‖1 - z / u * (w / v)‖ ≤ ‖z - u‖ + ‖w - v‖ := by
  have u₀ : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have v₀ : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  rw [norm_sub_rev, show z / u * (w / v) - 1 =
    (z / u - 1) * (w / v) + (w / v - 1) by ring]
  exact (norm_add_le ..).trans_eq (by
    rw [norm_mul, div_sub_one u₀, div_sub_one v₀, norm_div, norm_div, norm_div, hw, hu, hv]
    ring)

/-- The error is integrated against the same spatial kernel as the moment. -/
theorem diagonal_mass_le_moment (ν : Measure (Point × (ℂ × ℂ))) [IsFiniteMeasure ν]
    (κ : Measure Point) [IsProbabilityMeasure κ] {Z : Point → ℂ × ℂ} (mZ : Measurable Z)
    (hZ : ∀ p, ‖(Z p).1‖ = 1 ∧ ‖(Z p).2‖ = 1)
    (hν : ∀ᵐ q ∂ν, ‖q.2.1‖ = 1 ∧ ‖q.2.2‖ = 1) {B : ℝ≥0∞}
    (err : ∀ᵐ e ∂κ, (∫⁻ q, ‖q.2.1 - (Z (q.1 + e)).1‖ₑ +
      ‖q.2.2 - (Z (q.1 + e)).2‖ₑ ∂ν) ≤ B) :
    ν univ ≤ ‖translatedMoment ν κ Z 1 1‖ₑ + B := by
  let μ := ν.prod κ
  let f (x : (Point × (ℂ × ℂ)) × Point) :=
    x.1.2.1 / (Z (x.1.1 + x.2)).1 * (x.1.2.2 / (Z (x.1.1 + x.2)).2)
  have mz : Measurable (fun x : (Point × (ℂ × ℂ)) × Point => Z (x.1.1 + x.2)) :=
    mZ.comp (measurable_fst.fst.add measurable_snd)
  have mf : Measurable f := (measurable_fst.snd.fst.div mz.fst).mul
    (measurable_fst.snd.snd.div mz.snd)
  have units : ∀ᵐ x ∂μ, ‖x.1.2.1‖ = 1 ∧ ‖x.1.2.2‖ = 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := κ)).tendsto_ae hν
  have ig : Integrable f μ := Integrable.of_bound mf.aestronglyMeasurable 1 (by
    filter_upwards [units] with x hx
    simp [f, hx.1, hx.2, (hZ _).1, (hZ _).2])
  have moment : translatedMoment ν κ Z 1 1 = ∫ x, f x ∂μ := by
    simp [translatedMoment, μ, f]
  have mass : ‖∫ _x, (1 : ℂ) ∂μ‖ₑ = ν univ := by
    simp [μ, Measure.real_def, Measure.prod_apply, ← ofReal_norm]
  have split : (∫ _x, (1 : ℂ) ∂μ) = (∫ x, f x ∂μ) + ∫ x, (1 - f x) ∂μ := by
    rw [integral_sub (integrable_const _) ig]
    abel
  rw [← mass, split, moment]
  apply (eNorm_add_le ..).trans (add_le_add le_rfl ?_)
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  refine (lintegral_mono_ae (g := fun x => ‖x.1.2.1 - (Z (x.1.1 + x.2)).1‖ₑ +
    ‖x.1.2.2 - (Z (x.1.1 + x.2)).2‖ₑ) ?_).trans ?_
  · filter_upwards [units] with x hx
    simpa only [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      using ENNReal.ofReal_le_ofReal (diagonal_phase_error (z := x.1.2.1) hx.2
        (hZ (x.1.1 + x.2)).1 (hZ (x.1.1 + x.2)).2)
  · dsimp only [μ]
    rw [lintegral_prod_symm (fun x : (Point × (ℂ × ℂ)) × Point =>
      ‖x.1.2.1 - (Z (x.1.1 + x.2)).1‖ₑ + ‖x.1.2.2 - (Z (x.1.1 + x.2)).2‖ₑ)
      (((measurable_fst.snd.fst.sub mz.fst).eNorm.add
      (measurable_fst.snd.snd.sub mz.snd).eNorm).aemeasurable)]
    exact (lintegral_mono_ae err).trans_eq (by simp)

end Fourier

/-- A smaller measure can be used on the exceptional set without
changing the estimate for the good trajectories. -/
theorem Packing.weighted_centerPhase_error {ι κ : Type*} [Fintype ι] {a b : ℝ}
    (P : Packing ι a b) (Q : P.PlaneCompletion κ) (d : TransportDirection)
    {w : ι → ℝ} {T : ℝ}
    (le : ∀ p, ENNReal.ofReal (P.spreadDensity w p) ≤ ENNReal.ofReal (P.normalizedDensity T p))
    (hT : 0 ≤ T / P.waste) (hcut : T / P.waste ≤ slopeCutoffAngle)
    {Z : Point → ℂ} (mZ : Measurable Z) (hZ : ∀ p, ‖Z p‖ = 1)
    {G : Set Point} (mG : MeasurableSet G) {A B N : ℝ≥0∞}
    (bad : (∫⁻ p in Gᶜ, ENNReal.ofReal (P.spreadDensity w p)) ≤ B)
    (good : (∫⁻ p in G, ENNReal.ofReal (P.normalizedDensity T p) *
      ‖d.phase Q.tiles (d.scaledSection (P.waste ^ 2) p) - Z p‖ₑ) ≤ A)
    (mass : (∫⁻ p, ENNReal.ofReal (P.normalizedDensity T p)) ≤ N) :
    (∫⁻ q, ‖d.component q.2 - Z q.1‖ₑ ∂P.phaseEnergyMeasure w) ≤
      ENNReal.ofReal (2 * Real.pi * (T / P.waste)) * N + A + 2 * B := by
  let ρ (p : Point) := ENNReal.ofReal (P.normalizedDensity T p)
  let g (p : Point) := d.phase Q.tiles (d.scaledSection (P.waste ^ 2) p)
  let c := 2 * Real.pi * (T / P.waste)
  have hc : 0 ≤ c := mul_nonneg (by positivity) hT
  have mρ : Measurable ρ := (P.measurable_spreadDensity _).ennreal_ofReal
  have mg : Measurable g :=
    (d.measurable_phase Q.tiles Q.disjoint).comp (d.measurable_scaledSection _)
  have mc : Measurable d.component := by
    cases d <;> first | exact measurable_fst | exact measurable_snd
  rw [P.lintegral_phaseEnergyMeasure w (D := fun q => ‖d.component q.2 - Z q.1‖ₑ)
    ((mc.comp measurable_snd).sub (mZ.comp measurable_fst)).eNorm,
    ← lintegral_add_compl _ mG]
  let μ (p) := ENNReal.ofReal (P.spreadDensity w p)
  change (∫⁻ p in G, μ p * ‖d.component (P.phasePoint p).2 - Z p‖ₑ) +
    (∫⁻ p in Gᶜ, μ p * ‖d.component (P.phasePoint p).2 - Z p‖ₑ) ≤ _
  apply add_le_add
  · apply (lintegral_mono (fun p => mul_le_mul_left (le p) _)).trans
    refine (lintegral_mono (g := fun p => ENNReal.ofReal c * ρ p + ρ p * ‖g p - Z p‖ₑ) ?_).trans ?_
    · intro p
      by_cases hz : P.normalizedDensity T p = 0
      · simp [ρ, hz]
      obtain ⟨i, hi, ht⟩ := P.mem_tile_of_density_ne_zero hz
      have e := (d.centerPhase_error_of_completion P Q hi (ht.trans hcut)).trans
        (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * Real.pi))
      have tri := (norm_sub_le_norm_sub_add_norm_sub
        (d.component (P.phasePoint p).2) (g p) (Z p)).trans
        (add_le_add e le_rfl)
      have he := ENNReal.ofReal_le_ofReal tri
      rw [ENNReal.ofReal_add hc (norm_nonneg _)] at he
      simpa only [ρ, mul_add, ofReal_norm, mul_comm (ρ p) (ENNReal.ofReal c)] using
        mul_le_mul_right he (ρ p)
    · rw [lintegral_add_left (f := fun p => ENNReal.ofReal c * ρ p) (measurable_const.mul mρ),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add (mul_le_mul_right ((setLIntegral_le_lintegral ..).trans mass) _) good
  · calc
      _ ≤ ∫⁻ p in Gᶜ, 2 * μ p := by
        apply lintegral_mono
        intro p
        have hc' : ‖d.component (P.phasePoint p).2‖ = 1 := by cases d <;> exact norm_gridPhase _
        have he := norm_sub_le (d.component (P.phasePoint p).2) (Z p)
        rw [hc', hZ] at he
        have he' : ‖d.component (P.phasePoint p).2 - Z p‖ₑ ≤ 2 := by
          rw [← ofReal_norm, ← ENNReal.ofReal_ofNat (n := 2)]
          exact ENNReal.ofReal_le_ofReal (he.trans_eq (by norm_num))
        simpa [μ, mul_comm] using mul_le_mul_right he' (μ p)
      _ ≤ 2 * B := by rw [lintegral_const_mul' _ _ (by norm_num)]; gcongr

/-- The integrated center-phase error on a hard angular cutoff. The inputs
are an exceptional mass, an interior phase error, and a bound on total mass. -/
theorem Packing.centerPhase_error_integral {ι κ : Type*} [Fintype ι] {a b : ℝ}
    (P : Packing ι a b) (Q : P.PlaneCompletion κ) (d : TransportDirection)
    {T : ℝ} (hT : 0 ≤ T / P.waste) (hcut : T / P.waste ≤ slopeCutoffAngle)
    {Z : Point → ℂ} (mZ : Measurable Z) (hZ : ∀ p, ‖Z p‖ = 1)
    {G : Set Point} (mG : MeasurableSet G) {A B N : ℝ≥0∞}
    (bad : (∫⁻ p in Gᶜ, ENNReal.ofReal (P.normalizedDensity T p)) ≤ B)
    (good : (∫⁻ p in G, ENNReal.ofReal (P.normalizedDensity T p) *
      ‖d.phase Q.tiles (d.scaledSection (P.waste ^ 2) p) - Z p‖ₑ) ≤ A)
    (mass : (∫⁻ p, ENNReal.ofReal (P.normalizedDensity T p)) ≤ N) :
    (∫⁻ q, ‖d.component q.2 - Z q.1‖ₑ ∂P.smallPhaseMeasure T) ≤
      ENNReal.ofReal (2 * Real.pi * (T / P.waste)) * N + A + 2 * B :=
  P.weighted_centerPhase_error Q d (w := fun i =>
    if (P.tile i).inclination ≤ T / P.waste then (P.tile i).inclination ^ 2 else 0)
    (fun _ => le_rfl) hT hcut mZ hZ mG bad good mass

/-- Shifting the predicted phase costs its weighted translation error. -/
theorem Packing.weighted_shifted_centerPhase_error {ι : Type*} [Fintype ι] {a b : ℝ}
    (P : Packing ι a b) (d : TransportDirection) {T : ℝ}
    {ν : Measure (Point × (ℂ × ℂ))}
    (hT : ν ≤ P.smallPhaseMeasure T) {Z : Point → ℂ} (mZ : Measurable Z) (e : Point)
    {A B : ℝ≥0∞}
    (center : (∫⁻ q, ‖d.component q.2 - Z q.1‖ₑ ∂ν) ≤ A)
    (shift : (∫⁻ p, ENNReal.ofReal (P.normalizedDensity T p) * ‖Z p - Z (p + e)‖ₑ) ≤ B) :
    (∫⁻ q, ‖d.component q.2 - Z (q.1 + e)‖ₑ ∂ν) ≤ A + B := by
  have mc : Measurable d.component := by
    cases d <;> first | exact measurable_fst | exact measurable_snd
  refine (lintegral_mono (g := fun q : Point × (ℂ × ℂ) =>
    ‖d.component q.2 - Z q.1‖ₑ + ‖Z q.1 - Z (q.1 + e)‖ₑ) (fun q => ?_)).trans ?_
  · simpa only [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] using
      ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub (d.component q.2) (Z q.1)
        (Z (q.1 + e)))
  · rw [lintegral_add_left (f := fun q : Point × (ℂ × ℂ) => ‖d.component q.2 - Z q.1‖ₑ)
      ((mc.comp measurable_snd).sub (mZ.comp measurable_fst)).eNorm]
    refine add_le_add center ((lintegral_mono' hT le_rfl).trans ?_)
    rw [P.lintegral_smallPhaseMeasure T (D := fun q => ‖Z q.1 - Z (q.1 + e)‖ₑ)
        ((mZ.comp measurable_fst).sub (mZ.comp (measurable_fst.add_const e))).eNorm]
    exact shift

/-- Shifting the predicted phase costs its weighted translation error. -/
theorem Packing.shifted_centerPhase_error {ι : Type*} [Fintype ι] {a b : ℝ}
    (P : Packing ι a b) (d : TransportDirection) {Λ T : ℝ} (hΛ : 0 < Λ)
    (hT : 2 * Λ ≤ T / P.waste) {Z : Point → ℂ} (mZ : Measurable Z) (e : Point)
    {A B : ℝ≥0∞}
    (center : (∫⁻ q, ‖d.component q.2 - Z q.1‖ₑ ∂P.smallPhaseMeasure T) ≤ A)
    (shift : (∫⁻ p, ENNReal.ofReal (P.normalizedDensity T p) * ‖Z p - Z (p + e)‖ₑ) ≤ B) :
    (∫⁻ q, ‖d.component q.2 - Z (q.1 + e)‖ₑ ∂P.cutoffPhaseMeasure Λ) ≤ A + B := by
  apply (lintegral_mono' (P.cutoffPhaseMeasure_le_small hΛ hT) le_rfl).trans
  exact P.weighted_shifted_centerPhase_error d le_rfl mZ e center shift

end SquarePacking
