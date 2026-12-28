module

public import SquarePacking.WastedSpace.SharpWaste.LocalAngle
public import SquarePacking.WastedSpace.SharpWaste.CenterCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reference angles outside a single exceptional set

Charge the local waste and the center error together. The two thresholds
can be chosen independently, before fixing a packing, a radius or a cap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem discard_large_cost {F : Point → ℝ} (hi : Integrable F)
    (hn : ∀ z, 0 ≤ F z) :
    ∃ S : Set Point, MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (∫ z, F z) ∧
      ∀ z ∉ S, F z ≤ 1 := by
  let T := {z | 1 ≤ F z}
  refine ⟨toMeasurable volume T, measurableSet_toMeasurable _ _, ?_, ?_⟩
  · rw [measure_toMeasurable, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    apply meas_le_lintegral₀ hi.aemeasurable.ennreal_ofReal
    intro z hz
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ F z from hz)
  · exact fun z hz => le_of_not_ge fun h => hz (subset_toMeasurable volume T h)

private theorem cost_scaling {A b C M E τ t e : ℝ} (hA : 20 * A ≤ C)
    (hb : 40000 * b ≤ C) (hM : 0 < M) (hE : 0 ≤ E) (hτ : 0 < τ)
    (ht : 0 < t) :
    (2 * (100 * M / e)) ^ 2 * (b * E) / τ + A * (20 * M / e) * E / (t * e) ≤
      C * (M ^ 2 / τ + M / t) * E / e ^ 2 := by
  calc
    _ = (40000 * b * (M ^ 2 / τ) + 20 * A * (M / t)) * E / e ^ 2 := by ring
    _ ≤ _ := by
      rw [mul_add C]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right hb (by positivity))
        (mul_le_mul_of_nonneg_right hA (by positivity))) hE) (sq_nonneg _)

/-- For a finite packing, the same exceptional set works for all eligible
tiles at a center. Outside it the signed component also tracks β whenever
the center tilt lies below half the cap. -/
theorem packing_reference_estimate :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → ∀ {M e τ t : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 → 0 < τ → τ ≤ η → 0 < t →
      let tile := P.pinwheelCompletion
      let r := 20 * M / e
      ∃ S : Set Point, MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal (C * (M ^ 2 / τ + M / t) * P.waste / e ^ 2) ∧
      ∀ z ∉ S, boxWaste tile z (100 * M / e) ≤ τ ∧
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      let β := referenceAngle tile z r
      let a := angleError tile β
      |(tile i).signedAngle - β| ≤ t * e ∧
      (∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → (tile i).inclination ≤ δ / 2 →
        |signedField tile δ z - β| ≤ t * e) ∧
      (∀ j, (box z (r + 100) ∩ (tile j).closedTile).Nonempty →
        (tile j).inclination ≤ Real.pi / 8) ∧
      e * (∫ p in box z r, a p) + (∫ p in box z r, a p ^ 2) ≤
        C * M * boxWaste tile z (100 * M / e) := by
  obtain ⟨A, hA, centers⟩ := exists_center_error
  obtain ⟨B, η, hB, hη, localEst⟩ := local_angle_estimate.{0}
  let b := (diskArea 10).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  let C := B + 20 * A + 40000 * b
  refine ⟨C, η, by unfold C; positivity, hη, ?_⟩
  intro n L P hL M e τ t hM he he' hτ hτη ht tile r
  have hp : 0 < M := by linarith
  have hd := P.pinwheelCompletion_disjoint hL hL
  have hE := P.waste_nonneg hL hL
  have vol : volume (⋃ i, (tile i).closedTile)ᶜ = ENNReal.ofReal P.waste :=
    P.volume_pinwheelCompletion_uncovered hL
  have fin := vol.trans_ne ENNReal.ofReal_ne_top
  have hr : 1 ≤ r := (le_div_iff₀ he).mpr (by linarith)
  obtain ⟨D, iD, nD, dcost, cmp⟩ := centers tile hd fin hr
  let R := 100 * M / e
  obtain ⟨iK, kcost⟩ := integral_boxWaste tile fin (by unfold R; positivity : 0 ≤ R)
  rw [vol, ENNReal.toReal_ofReal hE] at kcost dcost
  have ni (z) := add_nonneg (div_nonneg (boxWaste_nonneg tile z R) hτ.le)
    (div_nonneg (nD z) (mul_pos ht he).le)
  obtain ⟨S, ms, size, good⟩ := discard_large_cost
    ((iK.div_const τ).add (iD.div_const (t * e))) ni
  refine ⟨S, ms, size.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · simp only [Pi.add_apply]
    rw [integral_add (iK.div_const τ) (iD.div_const (t * e)), integral_div,
      integral_div, kcost]
    exact (add_le_add le_rfl (div_le_div_of_nonneg_right dcost (mul_pos ht he).le)).trans
      (cost_scaling (by unfold C; linarith) (by unfold C; linarith) hp hE hτ ht)
  · intro z hz
    have goodz : boxWaste tile z R / τ + D z / (t * e) ≤ 1 := good z hz
    have low : boxWaste tile z R ≤ τ := (div_le_one hτ).mp
      ((le_add_of_nonneg_right (div_nonneg (nD z) (mul_pos ht he).le)).trans goodz)
    have err : D z ≤ t * e := (div_le_one (mul_pos ht he)).mp
      ((le_add_of_nonneg_left (div_nonneg (boxWaste_nonneg tile z R) hτ.le)).trans goodz)
    refine ⟨low, ?_⟩
    intro i hi small
    obtain ⟨raw, smooth⟩ := cmp z i hi (by linarith [Real.pi_pos])
    obtain ⟨arc, est⟩ := localEst tile hd z hM he he' (low.trans hτη) i hi small
    exact ⟨raw.trans err, fun hδ hs half => (smooth hδ hs half).trans err, arc,
      est.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by unfold C; linarith) hp.le) (boxWaste_nonneg ..))⟩

end SquarePacking.WastedSpace.SharpWaste
