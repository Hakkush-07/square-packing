module

public import SquarePacking.WastedSpace.SharpWaste.CapCenters
public import SquarePacking.WastedSpace.SharpWaste.AffineEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Affine approximation on finite packings

Fix a flatness tolerance α. The exceptional area is uniform in the
upper edge of the tilt band and in the cap. Both the smoothed and the
tilewise band imply the frequency test in the same reference frame.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem affine_exception_cost {A B η M e α E : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hη : 0 < η) (hm : 10 ≤ M)
    (he : 0 < e) (he' : e ≤ 1) (hα : 0 < α) (hα' : α ≤ 1 / 4) (hw : 0 ≤ E) :
    A * (M ^ 2 / (η * α) + M / (α / 2)) * E / e ^ 2 +
      (E + B * E / (α / 2 * e)) ≤
      (A * (1 / η + 2) + (1 + 2 * B)) * M ^ 2 * E / (α * e ^ 2) := by
  have mm : M ≤ M ^ 2 := by nlinarith
  have ee : e ≤ M ^ 2 := by linarith
  have ae : α * e ^ 2 ≤ M ^ 2 := by
    apply le_trans (mul_le_of_le_one_left (sq_nonneg e) (by linarith : α ≤ 1))
    nlinarith
  calc
    _ = (A * (M ^ 2 / η + 2 * M) + (α * e ^ 2 + 2 * B * e)) * E / (α * e ^ 2) := by
      field_simp
    _ ≤ _ := by
      rw [add_mul (A * _) (1 + _), mul_assoc A, add_mul (1 / η), add_mul (1 : ℝ),
        one_mul, one_div, inv_mul_eq_div]
      gcongr

private theorem center_in_band {ι : Type} {tile : ι → UnitSquare} {z : Point}
    {e α a T δ : ℝ} (he : 0 < e) (hα : 0 < α) (ha : 3 * α ≤ a)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (room : (T + a / 3) * e ≤ δ / 2)
    (covered : ∃ i, z ∈ (tile i).closedTile)
    (cap : ∀ i, z ∈ (tile i).closedTile →
      ‖capField tile δ z - capVector δ (tile i)‖ ≤ α / 2 * e)
    (band : ‖capField tile δ z‖ ∈ Icc (a * e) (T * e) ∨
      ∃ i, z ∈ (tile i).closedTile ∧ (tile i).inclination ∈ Icc (a * e) (T * e)) :
    ∃ i, z ∈ (tile i).closedTile ∧
      5 * (a / 3 * e) / 2 ≤ (tile i).inclination ∧
      (tile i).inclination ≤ T * e + a / 3 * e / 2 ∧
      (tile i).inclination ≤ δ / 2 ∧ (tile i).inclination ≤ Real.pi / 16 := by
  have h : 0 < a / 3 := by linarith
  rcases band with ⟨lo, hi⟩ | ⟨i, hi, lo, up⟩
  · obtain ⟨i, hi'⟩ := covered
    have cmp := (abs_norm_sub_norm_le _ _).trans (cap i hi')
    rw [norm_capVector hp hs] at cmp
    exact ⟨i, hi', cap_band h he hs room (tile i) (by linarith) hi
      (cmp.trans (by linarith [mul_le_mul_of_nonneg_right ha he.le]))⟩
  · have pos := mul_pos h he
    exact ⟨i, hi, by linarith, by linarith, by linarith, by linarith⟩

/-- Finite form of (A5) and (A6). One exceptional set serves all bands
with lower edge at least 3α and all caps with room for the upper edge.
The same unit phase works on the square and at every height. -/
theorem packing_affine_estimate :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {M e α : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 → 0 < α → α ≤ 1 / 4 →
      let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (A * M ^ 2 * P.waste / (α * e ^ 2)) ∧
        ∀ z ∉ S, ∀ {a T δ : ℝ}, 3 * α ≤ a → 0 < δ → δ ≤ Real.pi / 8 →
        (T + a / 3) * e ≤ δ / 2 →
        (‖capField tile δ z‖ ∈ Icc (a * e) (T * e) ∨
          ∃ i, z ∈ (tile i).closedTile ∧ (tile i).inclination ∈ Icc (a * e) (T * e)) →
        let frame := profileFrame tile z M e
        let β := frame.angle
        |Real.sin β| ∈ Icc (a / 3 * e) (2 * T * e) ∧
        |signedField tile δ z - β| ≤ α / 2 * e ∧
        |‖capField tile δ z‖ - abs β| ≤ α * e ∧
        ∀ b : ℂ, e ^ 2 * (∫ p in box z (10 * M / e), ‖horizontalCharacter tile p - b‖) ≤ α * M ^ 2 →
        ∃ c : ℂ, ‖c‖ = 1 ∧
          let D := C * M ^ 2 * boxWaste tile z (100 * M / e) / α
          let err := affineError tile frame c
          (∀ y ∈ Icc (z.2 - M / e) (z.2 + M / e),
            ∀ I ⊆ Icc (z.1 - M / e) (z.1 + M / e), e * (∫ x in I, err (x, y)) ≤ 2 * D) ∧
          e ^ 2 * (∫ p in box z (M / e), err p) ≤ 4 * M * D := by
  obtain ⟨A, ε, ha, hε, ref⟩ := packing_reference_estimate
  obtain ⟨B, hb, smoothed⟩ := packing_cap_estimate
  obtain ⟨C, τ, hc, ht, model⟩ := local_affine_estimate.{0}
  let η := min ε τ
  have hη : 0 < η := lt_min hε ht
  refine ⟨C, A * (1 / η + 2) + (1 + 2 * B), hc, by positivity, ?_⟩
  intro n L P hL M e α hm he he' hα hα' tile
  have hw := P.waste_nonneg hL hL
  have hsmall := (mul_le_of_le_one_right hη.le
    (by linarith : α ≤ 1)).trans (min_le_left ε τ)
  obtain ⟨S, ms, size, good⟩ := ref P hL hm he he' (mul_pos hη hα) hsmall (half_pos hα)
  obtain ⟨U, mu, cost, keep⟩ := smoothed P hL (mul_pos (half_pos hα) he)
  refine ⟨S ∪ U, ms.union mu, (measure_union_le _ _).trans ((add_le_add size cost).trans ?_), ?_⟩
  · have hm' : 0 < M := by linarith
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (affine_exception_cost ha hb hη hm he he' hα hα' hw)
  intro z hz a T δ hlo hp hs room band frame β
  obtain ⟨low, center⟩ := good z (fun h => hz (Or.inl h))
  obtain ⟨covered, cap⟩ := keep z (fun h => hz (Or.inr h))
  obtain ⟨i, hi, lo, up, half, small⟩ := center_in_band (tile := tile) he hα hlo hp hs room
    covered (fun i hi => cap i hi hp hs) band
  obtain ⟨raw, smooth, _⟩ := center i hi small
  have step : |(tile i).signedAngle - β| ≤ α / 2 * e := raw
  have freq := reference_sine_band (show 0 < a / 3 by linarith) he (tile i) lo up small
    (step.trans (by linarith [mul_le_mul_of_nonneg_right hlo he.le]))
  refine ⟨freq, smooth hp hs half, ?_, ?_⟩
  · have cmp := (abs_norm_sub_norm_le _ _).trans (cap i hi hp hs)
    rw [norm_capVector hp hs, min_eq_left (half.trans (by linarith))] at cmp
    have d := (abs_abs_sub_abs_le_abs_sub _ _).trans step
    rw [UnitSquare.abs_signedAngle] at d
    exact (abs_sub_le _ (tile i).inclination _).trans (by linarith)
  · have k := low.trans (mul_le_mul_of_nonneg_right (min_le_right ε τ) hα.le)
    exact model tile (P.pinwheelCompletion_disjoint hL hL) z hm he he' hα hα' k i hi small
      ((mul_le_mul_of_nonneg_right (by linarith : α ≤ a / 3) he.le).trans freq.1)

end SquarePacking.WastedSpace.SharpWaste
