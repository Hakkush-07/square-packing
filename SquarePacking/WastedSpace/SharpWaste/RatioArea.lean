module

public import SquarePacking.WastedSpace.SharpWaste.RatioBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Area of the exceptional set for a predicted phase ratio

Averaging the full local residual, including the varying signed angle,
allows the good-center predicate to be arbitrary.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem sine_correction {x : ℝ} (hx : |x| < Real.pi / 2) :
    |Real.sin x - x| ≤ |x| ^ 2 := by
  have s : x * Real.sinc x = Real.sin x := by
    by_cases eq : x = 0
    · simp [eq]
    rw [Real.sinc_of_ne_zero eq]
    field_simp
  rw [← s, show x * Real.sinc x - x = x * (Real.sinc x - 1) by ring, abs_mul, sq]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.sinc_le_one _))]
  have h := Real.abs_cos_sub_cos_le 0 x
  simp only [Real.cos_zero, zero_sub, abs_neg] at h
  linarith [Real.cos_le_sinc hx, le_abs_self (1 - Real.cos x)]

theorem ratio_area :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {e α δ τ h : ℝ}, 0 < e → e ≤ 1 → 0 < α → α ≤ 1 / 4 →
      0 < δ → δ ≤ Real.pi / 8 → 0 < τ → τ ≤ 1 → |h| ≤ 1 / e →
      let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (C * P.waste / (τ * α * e ^ 2)) ∧
        ∀ z ∈ box 0 L, z ∉ S → verticalFlat tile e α z →
        ∀ {T : ℝ}, (T + α) * e ≤ δ / 2 → ‖capField tile δ z‖ ∈ Icc (3 * α * e) (T * e) →
        shiftResidual (horizontalCharacter tile) h (signedField tile δ) z ≤
          τ + 2 * Real.pi * T ^ 2 * e := by
  obtain ⟨C, D, hc, hd, bound⟩ := ratio_band
  let b := (diskArea 10).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  refine ⟨D + C * 1001 ^ 2 * b, by positivity, ?_⟩
  intro n L P hL e α δ τ h he he' ha ha' hp hs ht ht' hh tile
  have hw := P.waste_nonneg hL hL
  have vol : volume (⋃ i, (tile i).closedTile)ᶜ = ENNReal.ofReal P.waste :=
    P.volume_pinwheelCompletion_uncovered hL
  have dis := P.pinwheelCompletion_disjoint hL hL
  obtain ⟨S, ms, size, keep⟩ := bound P hL he he' ha ha'
  obtain ⟨iw, mass⟩ := integral_wasteAt tile (vol.trans_ne ENNReal.ofReal_ne_top)
  change (∫ p, wasteAt tile p) = b * (volume (⋃ i, (tile i).closedTile)ᶜ).toReal at mass
  rw [vol, ENNReal.toReal_ofReal hw] at mass
  obtain ⟨g, ig, ng, total, matchg⟩ := box_cover_bound (measurable_wasteAt tile) iw
    (wasteAt_nonneg tile) (measurable_sineResidual dis hp h) (fun _ => norm_nonneg _)
    (integrableOn_sineResidual dis hp h) L (by positivity : 0 < 1 / e)
    (by positivity : 0 ≤ 1000 / e) (by positivity : 0 ≤ C / α / e ^ 2)
  rw [mass] at total
  obtain ⟨U, mu, cost, good⟩ := discard_large_cost (ig.div_const τ)
    (fun p => div_nonneg (ng p) ht.le)
  refine ⟨S ∪ U, ms.union mu, (measure_union_le _ _).trans ((add_le_add size cost).trans ?_), ?_⟩
  · rw [integral_div, ← ENNReal.ofReal_add (by positivity)
      (div_nonneg (integral_nonneg ng) ht.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [add_mul, add_div]
    apply add_le_add
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha.le ht') (sq_nonneg _))
    rw [div_le_iff₀ ht]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 * (1 / e)) ^ 2)
    apply total.trans_eq
    field_simp
    ring
  intro z hz out flat T room band
  have localBound := keep z (fun q => out (Or.inl q)) flat hp hs room band hh
  have point := (div_le_one ht).mp (good z (fun q => out (Or.inr q)))
  rw [matchg z hz (by
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    exact localBound)] at point
  let G := signedField tile δ
  have hG : |G z| ≤ T * e := (Complex.abs_re_le_norm (capField tile δ z)).trans band.2
  have small : |G z| < Real.pi / 2 := by linarith [mul_pos ha he, Real.pi_pos]
  unfold sineResidual at point
  apply (shiftResidual_change (H := horizontalCharacter tile) (fun _ => norm_axialPhase ..) h G
    (Real.sin ∘ G) z).trans
  refine add_le_add point ?_
  rw [Function.comp_apply, abs_sub_comm]
  calc
    _ ≤ 2 * Real.pi * (1 / e) * (T * e) ^ 2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity))
        ((sine_correction small).trans (pow_le_pow_left₀ (abs_nonneg _) hG 2))
        (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

end SquarePacking.WastedSpace.SharpWaste
