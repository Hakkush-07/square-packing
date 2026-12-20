module

public import SquarePacking.Fourier.DiagonalEstimate
public import SquarePacking.WastedSpace.BoundaryCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two inclination intervals in the diagonal energy estimate

Use transport up to Kv but saturate the phase rate at Kt. The error
is tested first on inclinations up to d. Extending the test to the
whole Fourier cutoff 2Λ costs the mass in (d,2Λ].
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TiltScales

variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

private theorem density_split {d Λ : ℝ} (he : 0 < P.waste) (p : Point) :
    ENNReal.ofReal (P.normalizedDensity (2 * P.waste * Λ) p) ≤
      ENNReal.ofReal (P.normalizedDensity (P.waste * d) p) +
        ENNReal.ofReal (P.spreadDensity (P.bandWeight d (2 * Λ)) p) := by
  apply le_trans _ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  unfold Packing.normalizedDensity Packing.spreadDensity rescaleField
  rw [← mul_add, show 2 * P.waste * Λ / P.waste = 2 * Λ by field_simp,
    mul_div_cancel_left₀ _ he.ne']
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold Packing.smallAngleDensity Packing.weightDensity
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases m : P.waste ^ 2 • p ∈ (P.tile i).openTile
  · rw [indicator_of_mem m, indicator_of_mem m, indicator_of_mem m]
    dsimp only
    by_cases le : (P.tile i).inclination ≤ 2 * Λ
    · rw [ite_eq_left le]
      by_cases ld : (P.tile i).inclination ≤ d
      · rw [ite_eq_left ld]
        exact le_add_of_nonneg_right (P.bandWeight_nonneg ..)
      rw [ite_eq_right ld, Packing.bandWeight, ite_eq_left ⟨lt_of_not_ge ld, le⟩, zero_add]
      exact pow_le_pow_left₀ (P.tile i).inclination_nonneg le 2
    rw [ite_eq_right le]
    exact add_nonneg (by split <;> positivity) (P.bandWeight_nonneg ..)
  · simp only [indicator_of_notMem m, add_zero, le_refl]

private theorem extend_prediction {d Λ B A : ℝ} (he : 0 < P.waste) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (G : Set Point) (mg : MeasurableSet G) (e : Point → ℝ≥0∞) (bd : ∀ p, e p ≤ 2)
    (bad : (∫⁻ p in Gᶜ, ENNReal.ofReal (P.normalizedDensity (P.waste * d) p)) ≤ ENNReal.ofReal B)
    (good : (∫⁻ p in G, ENNReal.ofReal (P.normalizedDensity (P.waste * d) p) * e p) ≤
      ENNReal.ofReal A) :
    (∫⁻ p, ENNReal.ofReal (P.normalizedDensity (2 * P.waste * Λ) p) * e p) ≤
      ENNReal.ofReal (A + B * 2 + P.tiltBand d (2 * Λ) * (2 * Λ) ^ 2 / P.waste ^ 2 * 2) := by
  let ρ (p) := ENNReal.ofReal (P.normalizedDensity (P.waste * d) p)
  let σ (p) := ENNReal.ofReal (P.spreadDensity (P.bandWeight d (2 * Λ)) p)
  have ms : Measurable σ := (P.measurable_spreadDensity _).ennreal_ofReal
  have mass : (∫⁻ p, σ p) = ENNReal.ofReal (P.tiltBand d (2 * Λ) * (2 * Λ) ^ 2 / P.waste ^ 2) := by
    have eq := (P.lintegral_phaseEnergyMeasure (P.bandWeight d (2 * Λ))
      (measurable_const (a := (1 : ℝ≥0∞)))).symm
    simpa only [σ, mul_one, lintegral_one, P.mass_phaseEnergyMeasure
      (P.bandWeight_nonneg d (2 * Λ)) he, P.sum_bandWeight] using eq
  have low : (∫⁻ p, ρ p * e p) ≤ ENNReal.ofReal A + ENNReal.ofReal B * 2 := by
    rw [← lintegral_add_compl _ mg]
    refine add_le_add good ?_
    apply (lintegral_mono (g := fun p => ρ p * 2)
      (fun p => mul_le_mul_right (bd p) _)).trans
    rw [lintegral_mul_const' _ _ (by norm_num)]
    exact mul_le_mul_left bad _
  apply le_trans (b := ∫⁻ p, ρ p * e p + σ p * 2)
  · apply lintegral_mono
    intro p
    apply (mul_le_mul_left (density_split P (d := d) he p) (e p)).trans
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_right (bd p) _)
  rw [lintegral_add_right _ (g := fun p => σ p * 2) (ms.mul measurable_const),
    lintegral_mul_const _ ms, mass,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add ha (by positivity),
    ENNReal.ofReal_mul hb, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  exact add_le_add low le_rfl

private def budget (C N K Λ t v d : ℝ) : ℝ :=
  let E := P.waste
  let H := P.tiltBand (K * t) (K * v) * (K * v) ^ 2
  C * (N * v ^ 2 + d * (H / E) + d) + C * (d / v) * 2 +
    P.tiltBand d (2 * Λ) * (2 * Λ) ^ 2 / E ^ 2 * 2

private theorem directional {C N K Λ t v d : ℝ} (he : 0 < P.waste)
    (hc : 0 < C) (hn : 0 < N) (hv : 0 < v) (hd : 0 < d)
    (dir : TransportDirection)
    (pred : P.DirectionalPhasePrediction P.pinwheelCompletion C K (P.waste * d) (P.waste * v)
      dir (N * v ^ 2 + d * (P.tiltBand (K * t) (K * v) * (K * v) ^ 2 / P.waste)) (K * t)) :
    let E := P.waste
    let tile := P.pinwheelCompletion
    ∃ (s : ℝ) (F : TransverseFlow (dir.velocity tile (K * v)) s),
      dir.ExteriorSection tile s ∧
      (∫⁻ p, ENNReal.ofReal (P.normalizedDensity (2 * E * Λ) p) *
        ‖dir.phase tile (dir.scaledSection (E ^ 2) p) -
          F.scaledPackingPhase dir tile (K * t) (E ^ 2) p‖ₑ) ≤
        ENNReal.ofReal (budget P C N K Λ t v d) := by
  intro E tile
  unfold Packing.DirectionalPhasePrediction at pred
  dsimp only at pred
  rw [mul_div_cancel_left₀ _ he.ne', mul_div_cancel_left₀ _ he.ne',
    mul_div_mul_left _ _ he.ne'] at pred
  obtain ⟨s, F, G, ext, mg, bad, good⟩ := pred
  refine ⟨s, F, ext, extend_prediction P he (by positivity) (by positivity) G mg _ ?_ bad good⟩
  intro p
  rw [← ofReal_norm, ← ENNReal.ofReal_ofNat (n := 2)]
  apply ENNReal.ofReal_le_ofReal
  apply (norm_sub_le ..).trans
  norm_num [TransportDirection.phase, TransverseFlow.scaledPackingPhase]

private theorem budget_le {C N K D Λ t v d : ℝ} (he : 0 < P.waste)
    (hc : 0 < C) (hn : 0 < N) (hD : 0 < D) (hl : 0 < Λ)
    (ht : 0 < t) (hv : 0 < v) (hv' : v ≤ 1) (hd : 0 < d) :
    let E := P.waste
    let H := P.tiltBand (K * t) (K * v) * (K * v) ^ 2
    let M := P.tiltBand d (2 * Λ) * (2 * Λ) ^ 2
    D * (E / Λ + t * E ^ 2) + 2 * (budget P C N K Λ t v d + 2 * 0) * E ^ 2 ≤
      (D + 2 * C * N + 6 * C + 4) *
        (E / Λ + t * E ^ 2 + v ^ 2 * E ^ 2 + d / v * E ^ 2 + d * E * H + M) := by
  intro E H M
  have ep : 0 < E := he
  have hm : 0 ≤ M := by unfold M; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  let A := D + 2 * C * N + 6 * C + 4
  calc
    _ = D * (E / Λ + t * E ^ 2) + 2 * C * N * (v ^ 2 * E ^ 2) +
        2 * C * (d * E ^ 2) + 4 * C * (d / v * E ^ 2) + 2 * C * (d * E * H) + 4 * M := by
      dsimp only [budget, E, H, M]
      field_simp
      ring
    _ ≤ A * (E / Λ + t * E ^ 2) + A * (v ^ 2 * E ^ 2) +
        2 * C * (d / v * E ^ 2) + 4 * C * (d / v * E ^ 2) + A * (d * E * H) + A * M := by
      have z : d ≤ d / v := le_div_self hd.le hv hv'
      gcongr <;> dsimp [A] <;> linarith [mul_pos hc hn]
    _ ≤ _ := by
      change _ ≤ A * _
      have q : 6 * C ≤ A := by dsimp [A]; linarith [mul_pos hc hn]
      linarith only [mul_le_mul_of_nonneg_right q (show 0 ≤ d / v * E ^ 2 by positivity)]

/-- The first interval pays for testing the prediction only on the
smallest inclinations. The second pays for truncating the rate earlier
than the velocity. Either interval may be empty. -/
theorem energy_bands :
    ∃ A > (0 : ℝ), ∃ K > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → 1 ≤ P.waste → ∀ {Λ t v d : ℝ},
      0 < Λ → Λ ≤ t → t ≤ v → v ≤ η → 0 < d →
      let E := P.waste
      let H := P.tiltBand (K * t) (K * v) * (K * v) ^ 2
      let M := P.tiltBand d (2 * Λ) * (2 * Λ) ^ 2
      P.smallAngleEnergy Λ ≤ A *
        (E / Λ + t * E ^ 2 + v ^ 2 * E ^ 2 + d / v * E ^ 2 + d * E * H + M) := by
  obtain ⟨C, K, δ, hC, hK, hδ, predict⟩ := exists_pinwheel_directional_prediction_at_scales.{0}
  obtain ⟨N, hN, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  obtain ⟨D, hD, estimate⟩ := exists_diagonal_at_scales K hK
  let η := min δ (min (1 / (4 * K)) (min (slopeCutoffAngle / 2) (1 / 16)))
  have hη : 0 < η := lt_min hδ (lt_min (by positivity)
    (lt_min (half_pos slopeCutoffAngle_pos) (by norm_num)))
  refine ⟨D + 2 * C * N + 6 * C + 4, by positivity, K, hK, η, hη, ?_⟩
  intro L n P hL hE Λ t v d hΛ le tv cap hd E H M
  obtain ⟨small, cap⟩ := le_min_iff.mp cap
  obtain ⟨speed, cap⟩ := le_min_iff.mp cap
  obtain ⟨angle, h16⟩ := le_min_iff.mp cap
  have ht := hΛ.trans_le le
  have hv := ht.trans_le tv
  have hk := (le_div_iff₀ (by positivity : 0 < 4 * K)).mp speed
  have he := zero_lt_one.trans_le hE
  have hl := zero_le_one.trans hL
  have dir (i : TransportDirection) := predict (Fin n) P hl hl (E * d) (E * v) he
    (mul_nonneg he.le hd.le) (mul_pos he hv) (by rwa [mul_div_cancel_left₀ _ he.ne'])
    N hN.le (coarse _ P hl hl) (mul_pos hK ht) (by
      rw [mul_div_cancel_left₀ _ he.ne']; exact mul_le_mul_of_nonneg_left tv hK.le) i
  dsimp only [E] at dir
  simp only [mul_div_cancel_left₀ _ he.ne', ← div_pow] at dir
  choose s F ext cost using fun i => directional P (Λ := Λ) he hC hN hv hd i (dir i)
  have vel : 2 * (K * v) ≤ 1 / 2 := by linarith
  have rate : 4 * K * t ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left tv hK.le]
  apply le_trans _ (budget_le P he hC hN hD hΛ ht hv (by linarith) hd)
  refine estimate P hL hL hE hΛ le (tv.trans h16) rate (by linarith) hΛ
    (by linarith) (fun _ => rfl) le_rfl (by unfold budget; dsimp; positivity)
    (mul_pos hK hv) vel ⟨s, F, univ, ext, MeasurableSet.univ, by simp, ?_⟩
  intro i
  simpa only [setLIntegral_univ] using cost i

/-- Control both boundary discrepancy and truncated angular energy by two
interval counts. The constant term covers waste below one. -/
theorem energy_and_defect_bands :
    ∃ A > (0 : ℝ), ∃ K > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → ∀ {Λ t v d : ℝ}, 0 < Λ → Λ ≤ t → t ≤ v → v ≤ η → 0 < d →
      let E := P.waste
      let H := P.tiltBand (K * t) (K * v) * (K * v) ^ 2
      let M := P.tiltBand d (2 * Λ) * (2 * Λ) ^ 2
      L * integerDistance L + P.smallAngleEnergy Λ ≤ A *
        (1 + E / Λ + t * E ^ 2 + v ^ 2 * E ^ 2 + d / v * E ^ 2 + d * E * H + M) := by
  obtain ⟨B, hB, K, hK, η, hη, est⟩ := energy_bands
  obtain ⟨N, hN, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  obtain ⟨C, u, δ, hC, hu, hδ, phase⟩ := exists_boundaryPhaseCost
  refine ⟨C * (2 * u + 1 + N + B) + (N+B), by positivity, K, hK,
    min η (min 1 (u * δ)), by positivity, ?_⟩
  intro L n P hl Λ t v d hΛ le tv cap hd E H M
  obtain ⟨hvη, cap⟩ := le_min_iff.mp cap
  obtain ⟨one, small⟩ := le_min_iff.mp cap
  have lp := zero_lt_one.trans_le hl
  have he : 0 ≤ E := P.waste_nonneg lp.le lp.le
  have ht := hΛ.trans_le le
  have hv := ht.trans_le tv
  have hh : 0 ≤ H := by unfold H; positivity
  have hm : 0 ≤ M := by unfold M; positivity
  let S := 1 + E / Λ + t * E ^ 2 + v ^ 2 * E ^ 2 + d / v * E ^ 2 + d * E * H + M
  have extra : 0 ≤ t * E ^ 2 + v ^ 2 * E ^ 2 + d / v * E ^ 2 + d * E * H + M := by positivity
  have big : 1 + E / Λ ≤ S := by dsimp [S]; linarith only [extra]
  have w : E ≤ E / Λ := le_div_self he hΛ (le.trans (tv.trans one))
  have sn : 1 ≤ S := by linarith only [big, w, he]
  have energy : P.smallAngleEnergy Λ ≤ (N+B) * S := by
    rcases le_total 1 E with large | little
    · have q := est P hl large hΛ le tv hvη hd
      change P.smallAngleEnergy Λ ≤ B *
        (E / Λ + t * E ^ 2 + v ^ 2 * E ^ 2 + d / v * E ^ 2 + d * E * H + M) at q
      rw [show E / Λ + t * E ^ 2 + v ^ 2 * E ^ 2 + d / v * E ^ 2 + d * E * H + M =
        S - 1 by dsimp [S]; ring] at q
      linarith only [q, hB, mul_le_mul_of_nonneg_left sn hN.le, hN]
    · have q := (P.smallAngleEnergy_le Λ).trans (coarse _ P lp.le lp.le)
      exact q.trans (mul_le_mul (le_add_of_nonneg_right hB.le)
        ((pow_le_one₀ he little).trans sn) (sq_nonneg _) (by positivity))
  obtain ⟨lo, hi⟩ := boundaryPhaseDefect_bounds L
  have dist : integerDistance L ≤ boundaryPhaseDefect L := by
    linarith [show 0 ≤ integerDistance L from abs_nonneg _]
  have c := (phase lp lp P (Λ / u) (by positivity)
    ((div_le_iff₀ hu).mpr (by linarith))).1
  rw [mul_div_cancel₀ _ hu.ne'] at c
  rw [add_mul]
  refine add_le_add ?_ energy
  apply (mul_le_mul_of_nonneg_left dist lp.le).trans
  apply c.trans
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have a : boundaryPhaseDefect L * E / (Λ / u) ≤ 2 * u * S := by
    rw [show boundaryPhaseDefect L * E / (Λ / u) = boundaryPhaseDefect L * u * (E / Λ) by
      rw [div_div_eq_mul_div]; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hi hu.le)
      (by linarith only [big]) (by positivity) (by positivity)
  change boundaryPhaseDefect L * E / (Λ / u) + E + P.smallAngleEnergy Λ ≤ _ * S
  linarith only [a, w, big, energy]

/-- Boundary discrepancy in terms of two interval counts, uniformly in
the tilts and the side length. The constant term covers waste below one. -/
theorem defect_bands :
    ∃ A > (0 : ℝ), ∃ K > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → ∀ {Λ t v d : ℝ}, 0 < Λ → Λ ≤ t → t ≤ v → v ≤ η → 0 < d →
      let E := P.waste
      let H := P.tiltBand (K * t) (K * v) * (K * v) ^ 2
      let M := P.tiltBand d (2 * Λ) * (2 * Λ) ^ 2
      L * integerDistance L ≤ A *
        (1 + E / Λ + t * E ^ 2 + v ^ 2 * E ^ 2 + d / v * E ^ 2 + d * E * H + M) := by
  obtain ⟨A, hA, K, hK, η, hη, bound⟩ := energy_and_defect_bands
  refine ⟨A, hA, K, hK, η, hη, ?_⟩
  intro L n P hl Λ t v d hΛ le tv cap hd
  exact (le_add_of_nonneg_right (P.smallAngleEnergy_nonneg Λ)).trans
    (bound P hl hΛ le tv cap hd)

end SquarePacking.WastedSpace.TiltScales
