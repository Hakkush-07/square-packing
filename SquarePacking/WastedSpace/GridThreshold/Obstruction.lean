module

public import SquarePacking.WastedSpace.GridThreshold.SideBounds
public import SquarePacking.WastedSpace.GridThreshold.Tests
public import SquarePacking.WastedSpace.GridThreshold.PhaseCount
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Waste forced by an extra tile

`gridWasteObstruction_of_sign_and_fourier` combines the two test estimates
with cell cancellation. The count of exceptional tiles and the axial estimate
then give the hypotheses of `gridWasteObstruction_of_cutoff_estimates`.
Daniel's bound on discarded energy closes the argument.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace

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

end SquarePacking.WastedSpace
