module

public import SquarePacking.WastedSpace.TiltScales.SignedCutoff
public import SquarePacking.Transport.BandPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Excluding the small-energy alternative above a grid

The determinant estimate counts displaced tiles even when large tilts occur.
The discarded energy H is at most a constant times Y². If H exceeds the
retained exceptional energy S, the signed estimate already forces r²S to
be large. Otherwise the determinant estimate forces r²(E+S) to be large.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TiltScales

open OrientationThreshold GridTile

private theorem large_exceptional {D T R r E Y A S F H U M : ℝ}
    (hD : 0 < D) (hT : 0 < T) (hR : 0 < R) (hr : 0 < r) (small : 809 * r ≤ 1)
    (e : 0 ≤ E) (y : 0 ≤ Y) (s : 0 ≤ S) (f : 0 ≤ F) (u : 0 ≤ U)
    (signed : 1 + Y / 4 + r * F ≤ 809 * r * S)
    (tail : H ≤ T * Y ^ 2) (cost : U ≤ Y + 2 * (F + H) + 1000000 * H)
    (sum : A ≤ 40 * E + 41 * S + 82 * H)
    (mass : S ≤ M * (R * r) ^ 2)
    (count : M ≤ D * (U * (2 * U + E) + A)) :
    let B : ℝ := 1010000
    min (1 / (T * 3236 ^ 2)) (1 / (D * (B * (2 * B + 1) + 123) * R ^ 2)) ≤
      r ^ 2 * (E + S) := by
  intro B
  have hB : 1 ≤ B := by norm_num [B]
  have bp := zero_lt_one.trans_le hB
  have one : 1 ≤ S := by
    linarith only [signed, mul_le_mul_of_nonneg_right small s, y, mul_nonneg hr.le f]
  have paid : Y ≤ 3236 * r * S := by linarith only [signed, mul_nonneg hr.le f]
  have off : F ≤ 809 * S := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [signed, y]
  rcases le_total S H with high | low
  · apply (min_le_left ..).trans
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le one)
    have h := high.trans (tail.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ y paid 2) hT.le))
    linarith only [h, show 0 ≤ T * r ^ 2 * S * E by positivity]
  · have cu : U ≤ B * S := by
      unfold B
      linarith only [cost, off, low, paid, mul_le_mul_of_nonneg_right small s, s]
    have bound : M ≤ D * (B * (2 * B + 1) + 123) * (S * (E + S)) := by
      have rhs : 2 * U + E ≤ (2 * B + 1) * (E + S) := by
        linarith only [cu, s, mul_nonneg bp.le e]
      have energy : A ≤ 123 * (S * (E + S)) := by
        linarith only [sum, low, e, le_mul_of_one_le_left (add_nonneg e s) one]
      apply count.trans
      rw [mul_assoc D]
      apply mul_le_mul_of_nonneg_left _ hD.le
      linarith only [mul_le_mul cu rhs (by positivity) (by positivity), energy]
    apply (min_le_right ..).trans
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le one)
    linarith only [mass.trans (mul_le_mul_of_nonneg_right bound (sq_nonneg (R*r)))]

/-- In the notation of Section 16, r²(E + S) is bounded away from zero
for every sufficiently large fixed cutoff multiplier K. No assumption is
made on the larger inclinations or on the number of orientations. -/
theorem exceptional_obstruction :
    ∃ K₀ > (0 : ℝ), ∀ K ≥ K₀, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ {k n : ℕ} {r : ℝ}, k ^ 2 < n → 0 < r → r ≤ η →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      let w := fun i => gridCutoff K r (P.tile i)
      c ≤ r ^ 2 * (P.waste + exceptionalEnergy P w) := by
  obtain ⟨K₀, η₀, hk, hη₀, signed⟩ := signed_cutoff
  obtain ⟨η₁, T, hη₁, hT, tail⟩ := exists_cutoffEnergy_tail_bound.{0}
  obtain ⟨D, hD, count⟩ := exceptional_count
  have hslit : 0 < AboveInt.slitThresholdConst := by norm_num [AboveInt.slitThresholdConst]
  refine ⟨K₀, hslit.trans_le hk, ?_⟩
  intro K hK
  have kp := hslit.trans_le (hk.trans hK)
  let R := 2 * K + AboveInt.slitThresholdConst
  have hR : 0 < R := by unfold R; positivity
  have ht : 0 < retentionThreshold := by norm_num [retentionThreshold]
  let B : ℝ := 1010000
  refine ⟨min (min η₀ η₁) (min retentionThreshold (retentionThreshold / R)), by positivity,
    min (1 / (T * 3236 ^ 2)) (1 / (D * (B * (2 * B + 1) + 123) * R ^ 2)),
    by unfold B; positivity, ?_⟩
  intro k n r hn hr tiny P w
  obtain ⟨left, right⟩ := le_min_iff.mp tiny
  obtain ⟨h₀, h₁⟩ := le_min_iff.mp left
  obtain ⟨sm, support⟩ := le_min_iff.mp right
  have le : R * r ≤ retentionThreshold := by rwa [mul_comm, ← le_div_iff₀ hR]
  have tiny' : retentionThreshold ≤ 1 / 1000 := by norm_num [retentionThreshold]
  have ha : 0 ≤ (k : ℝ) + r := by positivity
  have nn (i) : 0 ≤ w i := (gridCutoff_mem ..).1
  have upper (i) : w i ≤ 1 := (gridCutoff_mem ..).2
  have supp (i) : R * r < (P.tile i).inclination → w i = 0 := gridCutoff_zero kp hr _
  obtain ⟨tail₀, tail₁⟩ := tail (Fin n) P ha ha hr.le h₁ w nn upper
    (fun i => gridCutoff_one (hk.trans hK) hr _)
  have ct := count hr (sm.trans tiny') (le.trans tiny') P w upper supp
  have ax := angularEnergy_le P hr.le (by linarith) (le.trans (by linarith)) upper supp
  have gain := signed hK hr h₀ le P
  have one : (k : ℝ) ^ 2 + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  refine large_exceptional hD hT hR hr (by linarith) (P.waste_nonneg ha ha)
    (show 0 ≤ AboveInt.nonSlitWaste P r from ENNReal.toReal_nonneg)
    (exceptionalEnergy_nonneg P nn) (retainedOffEnergy_nonneg P nn)
    (add_nonneg (cost_nn P r) (mul_nonneg (by norm_num : (0:ℝ) ≤ 1000000) tail₀))
    ?_ tail₁ ?_ ax (exceptionalEnergy_count P upper supp) ct
  · linarith only [one, gain]
  · unfold cost
    linarith only [offEnergy_le P upper]

/-- At small kr³, even one extra tile forces exceptional energy of
order at least r^(-2) at inclinations bounded by a fixed multiple of r. -/
theorem exceptional_energy_lower :
    ∃ K₀ > (0 : ℝ), ∀ K ≥ K₀, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ {k n : ℕ} {r : ℝ}, k ^ 2 < n → 0 < r → r ≤ η → (k : ℝ) * r ^ 3 ≤ η →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      c ≤ r ^ 2 * exceptionalEnergy P (fun i => gridCutoff K r (P.tile i)) := by
  obtain ⟨K₀, hk, obs⟩ := exceptional_obstruction
  refine ⟨K₀, hk, fun K hK => ?_⟩
  obtain ⟨η, hη, c, hc, bound⟩ := obs K hK
  refine ⟨min η (min 1 (c/4)), by positivity, c/2, half_pos hc, ?_⟩
  intro k n r hn hr tiny reg P
  obtain ⟨small, cap⟩ := le_min_iff.mp tiny
  have one := cap.trans (min_le_left ..)
  have size := reg.trans ((min_le_right ..).trans (min_le_right ..))
  have card : (k : ℝ) ^ 2 + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
  have low : P.waste ≤ 2 * k * r := by
    rw [Packing.waste, Fintype.card_fin]
    linarith only [card, pow_le_one₀ hr.le one (n := 2)]
  linarith only [bound hn hr small P, mul_le_mul_of_nonneg_left low (sq_nonneg r), size]

end SquarePacking.WastedSpace.TiltScales

namespace SquarePacking.WastedSpace

open TiltScales

open Classical in
/-- Count tiles away from both grid lines whose inclination lies in (a,b]. -/
def exceptionalBand {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (a b : ℝ) : ℕ :=
  ((exceptionalTiles P b).filter fun i => a < (P.tile i).inclination).card

theorem exceptionalBand_le {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (a b : ℝ) :
    exceptionalBand P a b ≤ P.tiltBand a b := by
  classical
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨inside, lo⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lo, (Finset.mem_filter.mp inside).2.1⟩

private theorem exceptional_band_energy {n : ℕ} {L a b : ℝ} (P : Packing (Fin n) L L)
    {w : Fin n → ℝ} (upper : ∀ i, w i ≤ 1)
    (supp : ∀ i, b < (P.tile i).inclination → w i = 0) :
    exceptionalEnergy P w ≤ (n : ℝ) * a ^ 2 + (exceptionalBand P a b : ℝ) * b ^ 2 := by
  classical
  rw [← nsmul_eq_mul (exceptionalBand P a b), exceptionalBand, ← Finset.sum_const,
    Finset.sum_filter,
    exceptionalTiles, Finset.sum_filter]
  have eq : (n : ℝ) * a ^ 2 = ∑ _ : Fin n, a ^ 2 := by simp
  rw [eq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have le := mul_le_of_le_one_left (sq_nonneg (P.tile i).inclination) (upper i)
  have nn := (P.tile i).inclination_nonneg
  by_cases near : nearGridLine (P.tile i)
  · simp [near, sq_nonneg]
  simp only [near, not_false_eq_true, and_true, ite_false]
  split
  · rename_i hi
    split
    · exact le.trans ((pow_le_pow_left₀ nn hi 2).trans (le_add_of_nonneg_left (sq_nonneg _)))
    · rename_i lo
      simpa using le.trans (pow_le_pow_left₀ nn (le_of_not_gt lo) 2)
  · rename_i hi
    simp [supp i (lt_of_not_ge hi), sq_nonneg]

/-- When kr³ is small, a packing beating the grid has at least c/r⁴
nonupright tiles of inclination in (a/(Lr), Br]. Both centre coordinates
of each such tile are more than 1/10 from the nearest half-integer. -/
theorem exceptional_tiles_above_grid :
    ∃ a B η c : ℝ, 0 < a ∧ 0 < B ∧ 0 < η ∧ 0 < c ∧
      ∀ {k n : ℕ} {r : ℝ}, k ^ 2 < n → 0 < r → r ≤ η → (k : ℝ) * r ^ 3 ≤ η →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      c ≤ r ^ 4 * (exceptionalBand P (a / (((k : ℝ) + r) * r)) (B * r) : ℝ) := by
  obtain ⟨K, hK, est⟩ := exceptional_energy_lower
  obtain ⟨η, hη, c, hc, bound⟩ := est K le_rfl
  let B := 2 * K + AboveInt.slitThresholdConst
  have hb : 0 < B := by unfold B AboveInt.slitThresholdConst; positivity
  let a := Real.sqrt (c/2)
  refine ⟨a, B, η, c / (2 * B ^ 2), by unfold a; positivity, hb, hη, by positivity, ?_⟩
  intro k n r hn hr tiny reg P
  let L := (k : ℝ) + r
  have lp : 0 < L := by unfold L; positivity
  have area : (n : ℝ) ≤ L ^ 2 := by
    simpa only [Fintype.card_fin, sq] using P.card_le_area lp.le lp.le
  have small : r ^ 2 * (n * (a / (L * r)) ^ 2) ≤ c / 2 := by
    calc
      _ ≤ r ^ 2 * (L ^ 2 * (a / (L * r)) ^ 2) := by gcongr
      _ = a ^ 2 := by field_simp
      _ = c / 2 := Real.sq_sqrt (by positivity)
  have ct := exceptional_band_energy P (a := a / (L * r))
    (w := fun i => gridCutoff K r (P.tile i)) (fun i => (gridCutoff_mem ..).2)
    (b := B * r) (fun i => gridCutoff_zero hK hr _)
  rw [div_le_iff₀ (by positivity)]
  have mass := (bound hn hr tiny reg P).trans (mul_le_mul_of_nonneg_left ct (sq_nonneg r))
  linarith only [mass, small]

end SquarePacking.WastedSpace
