module

public import SquarePacking.WastedSpace.SharpWaste.AllTilts
public import SquarePacking.WastedSpace.SharpWaste.Charging
public import SquarePacking.WastedSpace.SharpWaste.EligibleRows
public import SquarePacking.WastedSpace.SharpWaste.SeparatedPairs
public import SquarePacking.WastedSpace.SharpWaste.SignedLines
public import SquarePacking.WastedSpace.SharpWaste.Spans
public import SquarePacking.WastedSpace.SharpWaste.StraightRatio
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Straight-line energy, affine phases and material windows

* `straight_line_energy` bounds the exceptional width in both directions.
* `packing_affine_estimate` supplies one phase model on a square and its rows.
* `all_tiltTail_bound` and `straight_section_moments` control tilt and speed.
* `straight_ratio` controls opposite shifts on the same straight columns.
* `separated_pairs` compares tilted rows under two marginal bounds.
* `retained_windows` and `eligible_rows` separate the two families of intervals.
* `packing_window`, `long_window` and `selected_slope` give uniform propagation.
* `packing_restart` and `selected_count` bound reset costs and piece counts.
* `comparison_resets` bounds the jumps for the interpolated comparison field.
* `comparison_cost` controls interpolation and excess over the tilt.
* `Charging.stage` and `Spans.packing_return` use one budget for both directions.
* `Spans.matched_tests` proves the sharp lower coefficient at fixed fractional part.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Real Filter

private theorem scale_cost {L E M : ℝ} (hp : 0 < L) (he : 0 ≤ E)
    (bound : E ≤ M * L ^ (3 / 5 : ℝ)) (C : ℝ) (hc : 0 < C) :
    let u := L ^ (-(1 / 20) : ℝ)
    C * (E / u ^ 6 + u ^ 6 * E ^ 2) / u ≤ C * (M + M ^ 2) * L ^ (19 / 20 : ℝ) := by
  intro u
  have up : 0 < u := by unfold u; positivity
  have cost := add_le_add (div_le_div_of_nonneg_right bound (pow_nonneg up.le 6))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he bound 2) (pow_nonneg up.le 6))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cost hc.le) up.le).trans_eq
  let x := L ^ (1 / 20 : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have h₁ : L ^ (3 / 5 : ℝ) = x ^ 12 := by
    unfold x
    rw [← rpow_mul_natCast hp.le, show (1 / 20 : ℝ) * (12 : ℕ) = 3 / 5 by norm_num]
  have h₂ : L ^ (19 / 20 : ℝ) = x ^ 19 := by
    unfold x
    rw [← rpow_mul_natCast hp.le, show (1 / 20 : ℝ) * (19 : ℕ) = 19 / 20 by norm_num]
  rw [h₁, h₂, show u = x⁻¹ from rpow_neg hp.le _]
  field_simp

private theorem scale_threshold {r u : ℝ} (hr : 0 ≤ r) (hu : u ≤ 1 - r) (hp : 0 < u) :
    2 * (1 - r) - 3 * u ≤ (2 - (u ^ 6) ^ 2) * (1 - r - u) := by
  have h : (u ^ 6) ^ 2 ≤ u := by
    rw [← pow_mul]
    exact pow_le_of_le_one hp.le (by linarith) (by decide)
  linarith only [mul_le_of_le_one_right (sq_nonneg (u ^ 6))
    (show 1 - r - u ≤ 1 by linarith), h]

end SquarePacking.WastedSpace.SharpWaste

namespace SquarePacking.WastedSpace

open SharpWaste Real Filter

/-- Both fields meet the threshold outside a common set of width O(L^(19/20)) per direction.
The tile count, orientation set and waste multiplier may all depend on the board. -/
theorem straight_line_energy :
    ∃ C > (0 : ℝ), ∀ {r : ℝ}, 0 < r → r < 1 → ∃ K : ℕ, ∀ k ≥ K,
      let L := (k : ℝ) + r
      let u := L ^ (-(1 / 20) : ℝ)
      ∀ {n : ℕ} (P : Packing (Fin n) L L) {M : ℝ}, P.waste ≤ M * L ^ (3 / 5 : ℝ) →
      ∀ d : TransportDirection,
      volume {x ∈ Icc 0 L | min (lineEnergy d (cappedTilt P (u ^ 6)) x)
          (lineEnergy d (signedField P.pinwheelCompletion u) x) ≤
          ENNReal.ofReal (2 * (1 - r) - 3 * u)} ≤
        ENNReal.ofReal (C * (M + M ^ 2) * L ^ (19 / 20 : ℝ)) := by
  obtain ⟨A, η₁, hA, h₁, raw⟩ := exists_capped_lineEnergy_bound
  obtain ⟨B, η₂, hB, h₂, lines⟩ := exists_signed_lineEnergy_bound
  let η := min η₁ η₂
  have hη : 0 < η := lt_min h₁ h₂
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro r hr hu
  have grow : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp grow
  obtain ⟨K, hK⟩ := eventually_atTop.1 (small.eventually (gt_mem_nhds
    (lt_min hη (lt_min (by positivity : 0 < Real.pi / 8) (lt_min hr (sub_pos.mpr hu))))))
  refine ⟨K, ?_⟩
  intro k hk L u n P M hM d
  have hp : 0 < L := by dsimp [L]; positivity
  have up : 0 < u := by dsimp [u]; positivity
  have step : u ≤ min η (min (Real.pi / 8) (min r (1 - r))) := (hK k hk).le
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (show u ≤ η ∧ u ≤ Real.pi / 8 ∧ u ≤ r ∧ u ≤ 1 - r by
    simpa only [le_min_iff] using step)
  have unit : u ≤ 1 := h₂.trans hu.le
  have le : u ^ 6 ≤ u := pow_le_of_le_one up.le unit (by decide)
  have sq : u ^ 6 ≤ u ^ 2 := pow_le_pow_of_le_one up.le unit (by decide)
  have small₁ := (le.trans h₀).trans (min_le_left ..)
  have small₂ := (le.trans h₀).trans (min_le_right ..)
  have hE := P.waste_nonneg hp.le hp.le
  have hM₀ : 0 ≤ M := nonneg_of_mul_nonneg_left (hE.trans hM) (by positivity)
  have a := (raw (pow_pos up 6) small₁ up h₂ h₃ P d).trans
    (ENNReal.ofReal_le_ofReal (scale_cost hp hE hM A hA))
  have b := (lines (pow_pos up 6) small₂ up h₁ sq up h₂ h₃ P d).trans
    (ENNReal.ofReal_le_ofReal (scale_cost hp hE hM B hB))
  apply le_trans _ ((measure_union_le ..).trans (add_le_add a b) |>.trans_eq ?_)
  · apply measure_mono
    rintro x ⟨hx, h⟩
    have low := h.trans (ENNReal.ofReal_le_ofReal (scale_threshold hr.le h₃ up))
    rcases min_le_iff.mp low with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul, add_mul]

end SquarePacking.WastedSpace
