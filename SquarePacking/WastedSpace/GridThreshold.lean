module

public import AboveInt
public import SquarePacking.WastedSpace.GridThreshold.FourierCells
public import SquarePacking.WastedSpace.GridThreshold.Retention
public import SquarePacking.WastedSpace.GridThreshold.PhaseCount
public import SquarePacking.WastedSpace.GridThreshold.SmoothedDerivatives

/-! # Side increments above a square grid

A packing beating its integer grid wastes at least a constant times `ε^(-3/2)`.
This yields the lower side increment `k^(-2/5) + m/k` for `1 ≤ m ≤ k` and an
exact grid plateau. The matching upper bound follows from a supplied upper
waste estimate.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace

/-- The waste estimate, stated for each packing beating its grid. -/
def GridWasteObstruction (η c : ℝ) : Prop :=
  ∀ (k n : ℕ) (ε : ℝ), k ^ 2 < n → 0 < ε → ε < η →
    ∀ P : Packing (Fin n) (k + ε) (k + ε), c ≤ ε ^ (3 / 2 : ℝ) * P.waste

/-- Assemble the waste obstruction from the manuscript's estimates for a
single cutoff on each packing. These are the off-slit cell bound, the first
bound on small-angle energy, the axial bound and the exceptional-tile bound.
Daniel's theorem supplies the discarded energy. -/
theorem gridWasteObstruction_of_cutoff_estimates {D η : ℝ} (hD : 1 ≤ D) (hη : 0 < η)
    (estimates : ∀ (k n : ℕ) (ε : ℝ), k ^ 2 < n → 0 < ε → ε < η →
      ∀ P : Packing (Fin n) (k + ε) (k + ε), ε ^ (3 / 2 : ℝ) * P.waste < η →
      ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧
        (∀ i, (P.tile i).inclination < 2 * AboveInt.slitThresholdConst * ε → w i = 1) ∧
        let X := cutoffEnergy P w
        let E := P.waste
        let A := P.angularEnergy
        AboveInt.nonSlitWaste P ε ≤ D * ε * X ∧
        X ≤ D * (1 + E + ε * E ^ 2) ∧
        X ≤ D * (E + (A - X) + ε ^ 2 * (E + A) ^ 2) ∧
        1 ≤ D * ε ^ 3 * (E + A) ^ 2) :
    ∃ δ > (0 : ℝ), GridWasteObstruction δ δ := by
  obtain ⟨η₁, T, hη₁, hT, tail⟩ := exists_cutoffEnergy_tail_bound.{0}
  let B := max D (T * D ^ 2)
  have hDB : D ≤ B := le_max_left ..
  have hD₀ := zero_lt_one.trans_le hD
  obtain ⟨δ, hδ, close⟩ := waste_scale_of_energy_estimates (hD.trans hDB)
  let t := min η (min η₁ δ)
  have htη : t ≤ η := min_le_left ..
  have htδ : t ≤ δ := (min_le_right ..).trans (min_le_right ..)
  refine ⟨t, lt_min hη (lt_min hη₁ hδ), fun k n ε hn he het P => ?_⟩
  by_cases hlarge : t ≤ ε ^ (3 / 2 : ℝ) * P.waste
  · exact hlarge
  obtain ⟨w, hw₀, hw₁, hone, hY, hF, hA, hm⟩ :=
    estimates k n ε hn he (het.trans_le htη) P ((lt_of_not_ge hlarge).trans_le htη)
  have hx : 0 ≤ cutoffEnergy P w :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (sq_nonneg _)
  have hside : 0 ≤ (k : ℝ) + ε := by positivity
  have hE := P.waste_nonneg hside hside
  have he₁ : ε ≤ η₁ := het.le.trans ((min_le_right ..).trans (min_le_left ..))
  obtain ⟨hlo, hhi⟩ := tail (Fin n) P hside hside he.le he₁ w hw₀ hw₁ hone
  have hXA := sub_nonneg.mp hlo
  apply htδ.trans (close he (het.trans_le htδ) hE hx hXA ?_ ?_ ?_ ?_)
  · exact hF.trans <| mul_le_mul_of_nonneg_right hDB (by positivity)
  · have hY₀ : 0 ≤ AboveInt.nonSlitWaste P ε := ENNReal.toReal_nonneg
    calc
      _ ≤ T * (AboveInt.nonSlitWaste P ε) ^ 2 := hhi
      _ ≤ T * (D * ε * cutoffEnergy P w) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY₀ hY 2) hT.le
      _ = T * D ^ 2 * (ε * cutoffEnergy P w) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)
  · exact hA.trans <| mul_le_mul_of_nonneg_right hDB (by positivity)
  · apply hm.trans
    gcongr

/-- Use the actual exceptional set in the two cell estimates. Its transverse
count and the resulting axial energy bound hold for arbitrary packings. Only
the two cell inequalities and the first Fourier bound enter here. -/
private theorem gridWasteObstruction_of_cell_and_fourier {D K η : ℝ} (hD : 1 ≤ D) (hK : 0 < K)
    (hη : 0 < η)
    (estimates : ∀ (k n : ℕ) (ε : ℝ), k ^ 2 < n → 0 < ε → ε < η →
      ∀ P : Packing (Fin n) (k + ε) (k + ε), ε ^ (3 / 2 : ℝ) * P.waste < η →
      ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧
        (∀ i, (P.tile i).inclination < 2 * AboveInt.slitThresholdConst * ε → w i = 1) ∧
        (∀ i, K * ε < (P.tile i).inclination → w i = 0) ∧
        AboveInt.nonSlitWaste P ε ≤ D * ε * cutoffEnergy P w ∧
        1 ≤ D * ε ^ 3 * (exceptionalTiles P (K * ε)).card ∧
        cutoffEnergy P w ≤ D * (1 + P.waste + ε * P.waste ^ 2)) :
    ∃ δ > (0 : ℝ), GridWasteObstruction δ δ := by
  obtain ⟨C, hC, count⟩ := exists_exceptionalTiles_card_bound
  let B := max D (max 40 (max (41 * K ^ 2 * C) (D * C)))
  let t := min η (min (3 / 25) (1 / (100 * K)))
  have hDB : D ≤ B := le_max_left ..
  have h40 : 40 ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hKC : 41 * K ^ 2 * C ≤ B :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hDC : D * C ≤ B :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  apply gridWasteObstruction_of_cutoff_estimates (hD.trans hDB)
    (show 0 < t from lt_min hη (lt_min (by norm_num) (by positivity)))
  intro k n ε hn he het P hsmall
  have htη : t ≤ η := min_le_left ..
  obtain ⟨w, hw₀, hw₁, hone, hsupp, hY, hm, hF⟩ :=
    estimates k n ε hn he (het.trans_le htη) P (hsmall.trans_le htη)
  have hside : 0 ≤ (k : ℝ) + ε := by positivity
  have hE := P.waste_nonneg hside hside
  have hcut : K * ε ≤ 1 / 100 := by
    have limit : ε ≤ 1 / (100 * K) := het.le.trans ((min_le_right ..).trans (min_le_right ..))
    linarith [(le_div_iff₀ (by positivity)).mp limit]
  have hε' : ε ≤ 3 / 25 := het.le.trans ((min_le_right ..).trans (min_le_left ..))
  have ax := cutoffEnergy_le_waste_add_exceptional P he.le hε' hcut w hw₁ hsupp
  have mc := count P hside hcut
  have wpos : 0 ≤ cutoffEnergy P w := Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (sq_nonneg _)
  have cmp : cutoffEnergy P w ≤ P.angularEnergy :=
    Finset.sum_le_sum (fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hw₁ i))
  have hD₀ := zero_lt_one.trans_le hD
  refine ⟨w, hw₀, hw₁, hone, hY.trans (by gcongr), hF.trans (by gcongr), ?_, ?_⟩
  · have u := mul_le_mul_of_nonneg_left mc (by positivity : 0 ≤ 41 * (K * ε) ^ 2)
    have b₁ := mul_le_mul_of_nonneg_right h40 (add_nonneg hE (sub_nonneg.mpr cmp))
    have b₂ := mul_le_mul_of_nonneg_right hKC
      (mul_nonneg (sq_nonneg ε) (sq_nonneg (P.waste + P.angularEnergy)))
    nlinarith only [ax, u, b₁, b₂]
  · have u := mul_le_mul_of_nonneg_left mc (by positivity : 0 ≤ D * ε ^ 3)
    have b := mul_le_mul_of_nonneg_right hDC
      (mul_nonneg (pow_nonneg he.le 3) (sq_nonneg (P.waste + P.angularEnergy)))
    nlinarith only [hm, u, b]

/-- The weak form of the masked sign that suffices: a sufficiently small
tile near either grid line has test mass at least one. -/
def GridTestNearLine : Prop :=
  ∃ (p : ℝ → ℝ) (η : ℝ), 0 < η ∧ Continuous p ∧ Function.Periodic p 1 ∧
    (∀ t, 0 ≤ p t) ∧ (∀ t, p t ≤ 1) ∧
    ∀ {ε : ℝ}, 0 < ε → ε < η → ∀ q : UnitSquare, q.inclination < η → nearGridLine q →
      1 ≤ ∫ z in q.closedTile, gridTest ε p z

/-- A slit-masked periodic weight of mean one has mass at least one on
every sufficiently small-inclination tile near either grid line. -/
theorem gridTestNearLine : GridTestNearLine := by
  obtain ⟨p, hp, per, h₀, h₁, zeroNear, hmean⟩ := exists_axial_profile
  refine ⟨p, GridTile.retentionThreshold, by norm_num [GridTile.retentionThreshold],
    hp, per, h₀, h₁, ?_⟩
  intro ε he he' q ha near
  have hes : ε ≤ 1 / 200 := he'.le.trans (by norm_num [GridTile.retentionThreshold])
  have small : q.inclination ≤ 1 / 100 := ha.le.trans (by norm_num [GridTile.retentionThreshold])
  have half : ε ≤ 1 / 2 := by linarith
  by_cases axis : q.inclination = 0
  · have bound := gridTest_deficit_le q he.le half hp per h₀ h₁
    rw [axis] at bound
    linarith
  have tilt := lt_of_le_of_ne q.inclination_nonneg (Ne.symm axis)
  by_cases lo : GridTile.slitOverlapLoss ε q ≤ q.inclination ^ 2 / 80
  · exact GridTile.gridTest_mass_near_of_small_overlap_loss q he.le hes hp per h₀ h₁
      zeroNear hmean small near lo
  by_cases raw : -(800 * ε * q.inclination ^ 2) < 1 - ∫ z in q.closedTile, extraSquareTest ε z
  · exact GridTile.gridTest_mass_of_core_coverage q he hes hp per h₀ h₁ zeroNear tilt small
      (GridTile.slitCoversCores_of_deficit q he he'.le tilt ha.le (lt_of_not_ge lo) raw)
  · have comp := gridTest_deficit_comparison q he.le half hp per h₀ h₁
    have hn : 0 ≤ retainedMean ε p := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro t _
      apply mul_nonneg _ (h₀ _)
      unfold retainedWeight
      split
      · exact inv_nonneg.mpr (by linarith)
      · exact le_rfl
    have pos : 0 < 1 + 200 * ε * retainedMean ε p := by positivity
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (comp.trans (by linarith)) pos)

/-- Section 6's diagonal-mode estimate before absorption. Only the coefficient
of `Y/(K ε)` must stay bounded independently of the cutoff constant `K`. -/
def GridCutoffFourierBound : Prop :=
  ∃ L K₁ : ℝ, 0 < L ∧ ∀ K ≥ K₁, ∃ F η : ℝ, 0 < F ∧ 0 < η ∧
    ∀ {k n : ℕ} {ε : ℝ}, k ^ 2 < n → 0 < ε → ε ≤ η →
    ∀ P : Packing (Fin n) (k + ε) (k + ε),
      let X := cutoffEnergy P (fun i => gridCutoff K ε (P.tile i))
      let E := P.waste
      let Y := AboveInt.nonSlitWaste P ε
      X ≤ L * Y / (K * ε) + F * (1 + E + ε * E ^ 2 + Real.sqrt ε * E * Y)

open Fourier MeasureTheory in
/-- Existence of the smooth phase from Sections 3–5, at the error scale
needed in the diagonal test. Its incoming value is one in both directions. -/
def GridCutoffPhaseBound : Prop :=
  ∃ K₁ : ℝ, ∀ K ≥ K₁, ∃ F η : ℝ, 0 < F ∧ 0 < η ∧
    ∀ {k n : ℕ} {ε : ℝ}, 1 ≤ k → k ^ 2 < n → 0 < ε → ε ≤ η →
    ∀ P : Packing (Fin n) (k + ε) (k + ε), ∃ ψ : Point → ℂ, ContDiff ℝ 2 ψ ∧
      (∀ p, ‖ψ p‖ ≤ 1) ∧ (∃ S : ℝ, 0 ≤ S ∧ ∀ p, ‖directional (1, 0) ψ p‖ ≤ S) ∧
      (∃ c : ℝ, ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → ψ p = 1) ∧
      Integrable (fun p => ‖directional (0, 1) (directional (1, 0) ψ) p‖) ∧
      gridPhaseError P K ε ψ ≤ F * (1 + P.waste + ε * P.waste ^ 2 +
        Real.sqrt ε * P.waste * AboveInt.nonSlitWaste P ε)

open Fourier MeasureTheory in
/-- The derivative estimates for the actual mollified diagonal phase. The two
centre predictions, the incoming value and smoothness are established separately. -/
def GridSmoothedDerivativeBound : Prop :=
  ∃ K₁ : ℝ, ∀ K ≥ K₁, ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∀ {k n : ℕ} {ε : ℝ}, 1 ≤ k → k ^ 2 < n → 0 < ε → ε ≤ η →
    ∀ P : Packing (Fin n) (k + ε) (k + ε),
    let tile := P.pinwheelCompletion
    ∀ (s : TransportDirection → ℝ)
      (F : (d : TransportDirection) → TransverseFlow (d.velocity tile (2 * Real.sqrt ε)) (s d)),
      let ψ := gridSmoothedPhase tile ε F
      let mixed := fun p => ‖directional (0, 1) (directional (1, 0) ψ) p‖
      Integrable mixed ∧
        24 * (∫ p, mixed p) + (∑ i, gridCutoff K ε (P.tile i) *
          ∫ p in (P.tile i).closedTile, tileDerivativeError 1 1 (P.tile i).inclination ψ p) ≤
        C * (1 + P.waste + ε * P.waste ^ 2 + Real.sqrt ε * P.waste * AboveInt.nonSlitWaste P ε)

theorem gridSmoothedDerivativeBound : GridSmoothedDerivativeBound := by
  refine ⟨1, fun K hK => ?_⟩
  obtain ⟨C, η, hC, hη, bound⟩ := exists_gridSmoothedPhase_derivative_bound
    (zero_lt_one.trans_le hK)
  refine ⟨C, η, hC, hη, ?_⟩
  intro k n ε _ _ he hes P tile s F ψ mixed
  have ha : 0 ≤ (k : ℝ) + ε := by positivity
  obtain ⟨hi, estimate⟩ := bound ha he hes P s F
  refine ⟨hi, estimate.trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  linarith only [P.waste_nonneg ha ha]

open Fourier MeasureTheory in
theorem gridCutoffPhaseBound_of_derivatives (derivatives : GridSmoothedDerivativeBound) :
    GridCutoffPhaseBound := by
  obtain ⟨K₁, bounds⟩ := derivatives
  refine ⟨max 1 K₁, ?_⟩
  intro K hK
  have hpos : 0 < K := zero_lt_one.trans_le ((le_max_left ..).trans hK)
  obtain ⟨B, η₁, hB, h₁, centers⟩ := exists_gridSmoothedPhase_center_bound hpos
  obtain ⟨C, η₂, hC, h₂, grad⟩ := bounds K ((le_max_right ..).trans hK)
  refine ⟨C + B, min η₁ η₂, add_pos hC hB, lt_min h₁ h₂, ?_⟩
  intro k n ε hk hn he hes P
  have ha : 0 ≤ (k : ℝ) + ε := by positivity
  obtain ⟨s, F, smooth, norm, bounded, incoming, predict⟩ :=
    centers ha he (hes.trans (min_le_left ..)) P
  obtain ⟨hi, cost⟩ := grad hk hn he (hes.trans (min_le_right ..)) P s F
  let ψ := gridSmoothedPhase P.pinwheelCompletion ε F
  refine ⟨ψ, smooth, norm, bounded, incoming, hi, ?_⟩
  have split : gridPhaseError P K ε ψ =
      (24 * (∫ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖) +
        ∑ i, gridCutoff K ε (P.tile i) *
          ∫ p in (P.tile i).closedTile, tileDerivativeError 1 1 (P.tile i).inclination ψ p) +
        ∑ i, gridCutoff K ε (P.tile i) * (P.tile i).inclination ^ 2 *
          ‖1 - centerMode (P.tile i) 1 1 * ∫ p in (P.tile i).closedTile, ψ p‖ := by
    simp only [gridPhaseError, diagonalPhaseError, mul_add, Finset.sum_add_distrib, mul_assoc,
      add_assoc]
  rw [split]
  apply (add_le_add cost predict).trans
  nlinarith only [mul_nonneg hB.le (P.waste_nonneg ha ha), hB.le]

theorem gridCutoffFourierBound_of_phase (phase : GridCutoffPhaseBound) :
    GridCutoffFourierBound := by
  obtain ⟨K₁, predict⟩ := phase
  obtain ⟨D, η₀, hD, h₀, bound⟩ := exists_gridCutoff_energy_of_phase
  refine ⟨2 * D, max K₁ AboveInt.slitThresholdConst, by positivity, ?_⟩
  intro K hK
  have cutK := (le_max_right ..).trans hK
  have hKp : 0 < K :=
    (by norm_num [AboveInt.slitThresholdConst] : 0 < AboveInt.slitThresholdConst).trans_le cutK
  let R := 2 * K + AboveInt.slitThresholdConst
  have hR : 0 < R := by dsimp [R, AboveInt.slitThresholdConst]; positivity
  obtain ⟨F, η, hF, hη, phase⟩ := predict K ((le_max_left ..).trans hK)
  refine ⟨2 * F + 4, min (min η₀ η) (min (1 / 2) ((1 / 260) / R)), by positivity,
    lt_min (lt_min h₀ hη) (lt_min (by norm_num) (by positivity)), ?_⟩
  intro k n ε hn he het P
  have ha : 0 ≤ (k : ℝ) + ε := by positivity
  have hk : 1 ≤ k := by
    by_contra! h
    have eq : k = 0 := by omega
    subst k
    have half : ε ≤ 1 / 2 := het.trans ((min_le_right ..).trans (min_le_left ..))
    have area := P.card_le_area ha ha
    simp only [Fintype.card_fin, Nat.cast_zero, zero_add] at area
    have hn' : 0 < n := by simpa using hn
    have low : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn')
    nlinarith only [area, low, mul_nonneg (sub_nonneg.mpr half) (show 0 ≤ ε + 1 / 2 by positivity)]
  have hcut : R * ε ≤ 1 / 260 := by
    rw [mul_comm, ← le_div_iff₀ hR]
    exact het.trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨ψ, smooth, norm, grad, inc, int, cost⟩ := phase hk hn he
    (het.trans ((min_le_left ..).trans (min_le_right ..))) P
  have energy := bound cutK he (het.trans ((min_le_left ..).trans (min_le_left ..)))
    hcut hk P smooth norm grad inc int
  have e := P.waste_nonneg ha ha
  have y : 0 ≤ AboveInt.nonSlitWaste P ε := ENNReal.toReal_nonneg
  have t₁ : 0 ≤ ε * P.waste ^ 2 := by positivity
  have t₂ : 0 ≤ Real.sqrt ε * P.waste * AboveInt.nonSlitWaste P ε := by positivity
  change _ ≤ 2 * D * AboveInt.nonSlitWaste P ε / (K * ε) + _
  rw [show 2 * D * AboveInt.nonSlitWaste P ε / (K * ε) =
    2 * (D / (K * ε) * AboveInt.nonSlitWaste P ε) by ring]
  nlinarith only [energy, cost, t₁, t₂]

/-- Combine the masked sign with the diagonal Fourier bound. The cutoff,
the cell cancellation, the transverse count, the axial packing estimate and
the absorption of the off-slit error are all proved for actual packings. -/
theorem gridWasteObstruction_of_sign_and_fourier (sign : GridTestNearLine)
    (fourier : GridCutoffFourierBound) : ∃ δ > (0 : ℝ), GridWasteObstruction δ δ := by
  obtain ⟨p, ρ, hρ, hp, per, hp₀, hp₁, signed⟩ := sign
  obtain ⟨L, K₁, hL, diagonal⟩ := fourier
  obtain ⟨K₀, η₀, hb, hη₀, cell⟩ := exists_gridCutoff_estimates
  let K := max K₀ (max K₁ (4 * 3232 * L))
  have hk₀ : K₀ ≤ K := le_max_left ..
  have hk₁ : K₁ ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hlarge : 4 * 3232 * L ≤ K := (le_max_right ..).trans (le_max_right ..)
  have hB : 0 < AboveInt.slitThresholdConst := by norm_num [AboveInt.slitThresholdConst]
  have hK := hB.trans_le (hb.trans hk₀)
  obtain ⟨F, η₁, hF, hη₁, diag⟩ := diagonal K hk₁
  let R := 2 * K + AboveInt.slitThresholdConst
  have hR : 0 < R := by dsimp [R]; positivity
  let D := max 3232 (max (808 * R ^ 2) (2 * F))
  have dY : 3232 ≤ D := le_max_left ..
  have dm : 808 * R ^ 2 ≤ D := (le_max_left ..).trans (le_max_right ..)
  have dF : 2 * F ≤ D := (le_max_right ..).trans (le_max_right ..)
  let η := min (min η₀ η₁) (min (min ρ (ρ / R)) (1 / (4 * F * 3232)))
  have hη : 0 < η := lt_min (lt_min hη₀ hη₁) (lt_min (lt_min hρ (div_pos hρ hR)) (by positivity))
  apply gridWasteObstruction_of_cell_and_fourier (show 1 ≤ D by linarith) hR hη
  intro k n ε hn he ht P hsmall
  have h₀ : ε ≤ η₀ := ht.le.trans ((min_le_left ..).trans (min_le_left ..))
  have h₁ : ε ≤ η₁ := ht.le.trans ((min_le_left ..).trans (min_le_right ..))
  have hρ' : ε < ρ :=
    ht.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..)))
  have hρR : R * ε < ρ := by
    have e : ε < ρ / R :=
      ht.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..)))
    rwa [lt_div_iff₀ hR, mul_comm] at e
  have smallE : ε ^ (3 / 2 : ℝ) * P.waste < 1 / (4 * F * 3232) :=
    hsmall.trans_le ((min_le_right ..).trans (min_le_right ..))
  let w := fun i => gridCutoff K ε (P.tile i)
  let X := cutoffEnergy P w
  let E := P.waste
  let Y := AboveInt.nonSlitWaste P ε
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => mul_nonneg (gridCutoff_mem K ε _).1 (sq_nonneg _)
  have hE := P.waste_nonneg (by positivity : 0 ≤ (k : ℝ) + ε) (by positivity)
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  have hn' : (k : ℝ) ^ 2 + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  obtain ⟨hc, hm⟩ := cell hk₀ he h₀ P
  change (n : ℝ) - (k : ℝ) ^ 2 + Y / 4 ≤ 808 * ε * X at hc
  have off : Y ≤ 3232 * ε * X := by linarith
  have loss := hm hp per hp₀ hp₁ (fun q hq => signed he hρ' q (hq.trans_lt hρR))
  refine ⟨w, fun i => (gridCutoff_mem ..).1, fun i => (gridCutoff_mem ..).2,
    fun i => gridCutoff_one (hb.trans hk₀) he _, fun i => gridCutoff_zero hK he _,
    off.trans (by gcongr), ?_, ?_⟩
  · change _ ≤ 808 * ε * (R * ε) ^ 2 * (exceptionalTiles P (R * ε)).card at loss
    have b := mul_le_mul_of_nonneg_right dm
      (by positivity : 0 ≤ ε ^ 3 * ((exceptionalTiles P (R * ε)).card : ℝ))
    nlinarith only [hn', loss, hY, b]
  · have first : L * Y / (K * ε) ≤ X / 4 := by
      rw [div_le_iff₀ (mul_pos hK he)]
      nlinarith only [mul_le_mul_of_nonneg_left off hL.le,
        mul_le_mul_of_nonneg_right hlarge (mul_nonneg he.le hX)]
    have hsqrt : ε * Real.sqrt ε = ε ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.rpow_add_one he.ne', mul_comm]
    have small' : (4 * F * 3232) * (ε * Real.sqrt ε * E) ≤ 1 := by
      rw [hsqrt, mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp smallE |>.le
    have second : F * Real.sqrt ε * E * Y ≤ X / 4 := by
      have a := mul_le_mul_of_nonneg_left off (show 0 ≤ F * Real.sqrt ε * E by positivity)
      nlinarith only [a, mul_le_mul_of_nonneg_right small' hX]
    have four := diag hn he h₁ P
    change X ≤ L * Y / (K * ε) + F * (1 + E + ε * E ^ 2 + Real.sqrt ε * E * Y) at four
    have out : X ≤ (2 * F) * (1 + E + ε * E ^ 2) := by linarith only [four, first, second]
    exact out.trans (mul_le_mul_of_nonneg_right dF (by positivity))

/-- An optimal packing either has the grid count or incurs the waste obstruction. -/
theorem minimumWaste_above_grid_of_obstruction {η c ε : ℝ} (h : GridWasteObstruction η c)
    (k : ℕ) (hε : 0 < ε) (hη : ε < η) :
    min (2 * k * ε + ε ^ 2) (c / ε ^ (3 / 2 : ℝ)) ≤ minimumWaste (k + ε) := by
  let x := (k : ℝ) + ε
  obtain ⟨P⟩ := packingNumber_attained x x
  by_cases hn : k ^ 2 < packingNumber x x
  · apply (min_le_right ..).trans
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hε _)).mpr
    simpa [Packing.waste, minimumWaste, x, mul_comm] using h k _ ε hn hε hη P
  · apply (min_le_left ..).trans
    have hle : (packingNumber x x : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast le_of_not_gt hn
    change _ ≤ x * x - packingNumber x x
    dsimp [x] at *
    linarith only [hle, show ((k : ℝ) + ε) * (k + ε) = k ^ 2 + 2 * k * ε + ε ^ 2 by ring]

private theorem gridPower_mul (k : ℕ) (hk : 0 < (k : ℝ)) :
    (k : ℝ) * (k : ℝ) ^ (-(2 / 5) : ℝ) = (k : ℝ) ^ (3 / 5 : ℝ) := by
  simpa only [Real.rpow_one, show (1 + -(2 / 5) : ℝ) = 3 / 5 by norm_num] using
    (Real.rpow_add hk 1 (-(2 / 5) : ℝ)).symm

/-- For at least `k^(3/5)` additions the two-fifths lower scale
follows from area and the next integer grid. -/
theorem minimumSide_extra_two_fifths_of_many {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k)
    (hmany : (k : ℝ) ^ (3 / 5 : ℝ) ≤ m) :
    ((k : ℝ) ^ (-(2 / 5) : ℝ) + m / (k : ℝ)) / 6 ≤ minimumSide (k ^ 2 + m) - k := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp : (k : ℝ) ^ (-(2 / 5) : ℝ) ≤ m / (k : ℝ) := by
    rw [le_div_iff₀ hkpos, mul_comm, gridPower_mul k hkpos]
    exact hmany
  have ha : (m : ℝ) / k ≤ 3 * (minimumSide (k ^ 2 + m) - k) := by
    rw [div_le_iff₀ hkpos]
    exact (extra_count_le_side_increment hk hm).trans_eq (by ring)
  linarith

/-- The small-side obstruction implies the sharp lower scale for all the first
`k` extra tiles, including the first. -/
theorem minimumSide_extra_lower_of_obstruction {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (h : GridWasteObstruction η c) :
    ∃ a > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
      a * ((k : ℝ) ^ (-(2 / 5) : ℝ) + m / (k : ℝ)) ≤ minimumSide (k ^ 2 + m) - k := by
  let a := min (1 / 3 : ℝ) (min (min η 1) ((c / 2) ^ (2 / 5 : ℝ)))
  have ha : 0 < a := lt_min (by norm_num) (lt_min (lt_min hη zero_lt_one) (by positivity))
  refine ⟨a / 2, half_pos ha, fun k m hk hm hmk => ?_⟩
  let s := minimumSide (k ^ 2 + m)
  let ε := s - k
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk₁
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcount : (m : ℝ) ≤ 3 * k * ε := extra_count_le_side_increment hk hmk
  have hε : 0 < ε := by
    by_contra! hnonpos
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3 * (k : ℝ) by positivity) hnonpos]
  have hfrac : a * (m / (k : ℝ)) ≤ ε := by
    have ham : a ≤ 1 / 3 := min_le_left ..
    calc
      _ ≤ 1 / 3 * (m / (k : ℝ)) := mul_le_mul_of_nonneg_right ham (by positivity)
      _ ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ hk₀]
        linarith only [hcount, mul_comm (k : ℝ) ε, mul_assoc (3 : ℝ) k ε]
  have hpow : a * (k : ℝ) ^ (-(2 / 5) : ℝ) ≤ ε := by
    have hsmall : a ≤ min η 1 := (min_le_right ..).trans (min_le_left ..)
    by_cases he : ε < min η 1
    · have hside : (k : ℝ) + ε = s := by dsimp [ε]; ring
      have hP : Nonempty (Packing (Fin (k ^ 2 + m)) (k + ε) (k + ε)) :=
        hside ▸ (minimumSide_attained (k ^ 2 + m)).2
      obtain ⟨Q⟩ := hP
      have hw := h k _ ε (by omega) hε (he.trans_le (min_le_left ..)) Q
      have hwaste : Q.waste ≤ 2 * k * ε := by
        simp only [Packing.waste, Fintype.card_fin, Nat.cast_add, Nat.cast_pow]
        have he₁ := he.trans_le (min_le_right ..)
        nlinarith [mul_nonneg hε.le (sub_nonneg.mpr he₁.le)]
      have hprod : c / 2 ≤ (k : ℝ) * ε ^ (5 / 2 : ℝ) := by
        rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hε, Real.rpow_one]
        nlinarith only [hw, mul_le_mul_of_nonneg_left hwaste (Real.rpow_nonneg hε.le (3 / 2 : ℝ))]
      have hroot := Real.rpow_le_rpow (by positivity) hprod (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rw [Real.mul_rpow hk₀.le (by positivity), ← Real.rpow_mul hε.le,
        show (5 / 2 : ℝ) * (2 / 5) = 1 by norm_num, Real.rpow_one] at hroot
      have ha' : a ≤ (c / 2) ^ (2 / 5 : ℝ) := (min_le_right ..).trans (min_le_right ..)
      rw [Real.rpow_neg hk₀.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hk₀ _),
        mul_comm ε]
      exact ha'.trans hroot
    · have hkpow := Real.rpow_le_one_of_one_le_of_nonpos hk₁ (by norm_num : (-(2 / 5) : ℝ) ≤ 0)
      exact (mul_le_of_le_one_right ha.le hkpow).trans (hsmall.trans (le_of_not_gt he))
  change _ ≤ ε
  linarith only [hpow, hfrac]

/-- Every packing that beats its integer grid wastes at least a constant
times the inverse three-halves power of its side increment. -/
theorem exists_gridWasteObstruction : ∃ δ > (0 : ℝ), GridWasteObstruction δ δ :=
  gridWasteObstruction_of_sign_and_fourier gridTestNearLine
    (gridCutoffFourierBound_of_phase
      (gridCutoffPhaseBound_of_derivatives gridSmoothedDerivativeBound))

/-- The sharp lower bound on the side needed for the first `k` extra
tiles, allowing independent rotations. The same constant works for all `k` and `m`. -/
theorem minimumSide_extra_lower :
    ∃ a > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
      a * ((k : ℝ) ^ (-(2 / 5) : ℝ) + m / (k : ℝ)) ≤ minimumSide (k ^ 2 + m) - k := by
  obtain ⟨δ, hδ, obstruction⟩ := exists_gridWasteObstruction
  exact minimumSide_extra_lower_of_obstruction hδ hδ obstruction

/-- One additional square needs a side increment of order at least `k^(-2/5)`. -/
theorem minimumSide_one_more_two_fifths :
    ∃ a > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      a * (k : ℝ) ^ (-(2 / 5) : ℝ) ≤ minimumSide (k ^ 2 + 1) - k := by
  obtain ⟨a, ha, lower⟩ := minimumSide_extra_lower
  refine ⟨a, ha, fun k hk => ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ha.le).trans
    (lower k 1 hk le_rfl hk)

/-- Below the first-tile threshold the count and the waste agree exactly
with the integer grid, including the left endpoint. -/
theorem grid_plateau_of_obstruction {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (h : GridWasteObstruction η c) :
    ∃ a > (0 : ℝ), ∀ (k : ℕ) (t : ℝ), 1 ≤ k → 0 ≤ t → t < a * (k : ℝ) ^ (-(2 / 5) : ℝ) →
      packingNumber (k + t) (k + t) = k ^ 2 ∧ minimumWaste (k + t) = 2 * k * t + t ^ 2 := by
  obtain ⟨a, ha, lower⟩ := minimumSide_extra_lower_of_obstruction hη hc h
  refine ⟨a, ha, fun k t hk ht hsmall => ?_⟩
  let x := (k : ℝ) + t
  have hx : 0 ≤ x := add_nonneg (Nat.cast_nonneg k) ht
  have hkx : (k : ℝ) ≤ x := le_add_of_nonneg_right ht
  have hcount : packingNumber x x = k ^ 2 := by
    apply le_antisymm
    · by_contra! hmore
      have hside : minimumSide (k ^ 2 + 1) ≤ x := minimumSide_le_iff.mpr
        ⟨hx, (nonempty_packing_iff hx hx).mpr hmore⟩
      have hfirst := lower k 1 hk le_rfl hk
      dsimp [x] at hside
      push_cast at hfirst
      nlinarith only [hfirst, hsmall, hside, mul_nonneg ha.le (by positivity : 0 ≤ 1 / (k : ℝ))]
    · simpa [sq] using packingNumber_mono hx hx hkx hkx
  refine ⟨hcount, ?_⟩
  change x * x - packingNumber x x = _
  rw [hcount]
  push_cast
  dsimp only [x]
  ring

/-- Exact grid count and optimal waste throughout the two-fifths plateau. -/
theorem grid_plateau_two_fifths :
    ∃ a > (0 : ℝ), ∀ (k : ℕ) (t : ℝ), 1 ≤ k → 0 ≤ t → t < a * (k : ℝ) ^ (-(2 / 5) : ℝ) →
      packingNumber (k + t) (k + t) = k ^ 2 ∧ minimumWaste (k + t) = 2 * k * t + t ^ 2 := by
  obtain ⟨δ, hδ, obstruction⟩ := exists_gridWasteObstruction
  exact grid_plateau_of_obstruction hδ hδ obstruction

/-- Inverting the Bui–McClenagan upper estimate. An eventual bound suffices
because the next integer grid handles every small side. -/
theorem minimumSide_extra_upper_of_waste {x₀ B : ℝ} (hB : 0 ≤ B)
    (upper : ∀ x : ℝ, x₀ ≤ x → minimumWaste x ≤ B * x ^ (3 / 5 : ℝ)) :
    ∃ C > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
      minimumSide (k ^ 2 + m) - k ≤ C * ((k : ℝ) ^ (-(2 / 5) : ℝ) + m / (k : ℝ)) := by
  let C := max 1 (max x₀ (B * (2 : ℝ) ^ (3 / 5 : ℝ)))
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C, zero_lt_one.trans_le hC, fun k m hk hm hmk => ?_⟩
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk₁
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let δ := C * ((k : ℝ) ^ (-(2 / 5) : ℝ) + m / (k : ℝ))
  let x := (k : ℝ) + δ
  have hδ : 0 ≤ δ := mul_nonneg (zero_le_one.trans hC) (by positivity)
  by_cases hlarge : 1 ≤ δ
  · linarith only [minimumSide_extra_le_one hmk, hlarge]
  have hδsmall : δ < 1 := lt_of_not_ge hlarge
  have hscaled : (k : ℝ) * δ = C * ((k : ℝ) ^ (3 / 5 : ℝ) + m) := by
    dsimp [δ]
    rw [mul_left_comm, mul_add, gridPower_mul k hk₀, mul_div_cancel₀ _ hk₀.ne']
  have hCx : C ≤ (k : ℝ) := by
    have h₁ : 1 ≤ (k : ℝ) ^ (3 / 5 : ℝ) + m := by linarith [Real.rpow_nonneg hk₀.le (3 / 5 : ℝ)]
    have := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hC)
    nlinarith only [this, hscaled, mul_le_mul_of_nonneg_left hδsmall.le hk₀.le]
  have hx₀ : x₀ ≤ x := ((le_max_left ..).trans (le_max_right ..) : x₀ ≤ C) |>.trans
    (hCx.trans (le_add_of_nonneg_right hδ))
  have hxpos : 0 ≤ x := add_nonneg hk₀.le hδ
  have hxdouble : x ≤ 2 * k := by dsimp [x]; linarith
  have hp := Real.rpow_le_rpow hxpos hxdouble (by norm_num : (0 : ℝ) ≤ 3 / 5)
  rw [Real.mul_rpow (by norm_num) hk₀.le] at hp
  have hcost : minimumWaste x ≤ C * (k : ℝ) ^ (3 / 5 : ℝ) := calc
    _ ≤ B * x ^ (3 / 5 : ℝ) := upper x hx₀
    _ ≤ B * ((2 : ℝ) ^ (3 / 5 : ℝ) * (k : ℝ) ^ (3 / 5 : ℝ)) := mul_le_mul_of_nonneg_left hp hB
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact (le_max_right ..).trans (le_max_right ..)
  have hnum : k ^ 2 + m ≤ packingNumber x x := by
    have hmC := mul_le_mul_of_nonneg_right hC (show 0 ≤ (m : ℝ) by positivity)
    change x * x - packingNumber x x ≤ _ at hcost
    dsimp only [x] at hcost
    have hxcount : (k : ℝ) ^ 2 + m ≤ (packingNumber x x : ℝ) := by
      nlinarith only [hcost, hscaled, hmC, sq_nonneg δ, mul_nonneg hk₀.le hδ]
    exact_mod_cast hxcount
  have hside := minimumSide_le_iff.mpr ⟨hxpos, (nonempty_packing_iff hxpos hxpos).mpr hnum⟩
  change _ ≤ δ
  linarith only [hside, show x = (k : ℝ) + δ from rfl]

end SquarePacking.WastedSpace
