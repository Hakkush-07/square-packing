module

public import SquarePacking.WastedSpace.SharpWaste.WeightedSwing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated physical oscillation on both axes

Use scale s for transport, s² for inclination and 100/s² for the
spatial window. The only requirement on the waste budget R is Rs ≥ 1.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem band_swing_bound :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → 0 < P.waste →
      ∀ {s R : ℝ}, 0 < s → s ≤ δ → P.waste ≤ R → 1 ≤ R * s → ∀ d : TransportDirection,
      let H := character P.pinwheelCompletion d
      let f := fun z => taper P (s ^ 2) z * phaseSwing H z (100 / s ^ 2)
      Integrable f ∧ (s ^ 2) ^ 2 * (∫ z, f z) ≤ C * (R ^ 2 * s) := by
  obtain ⟨A, δ, ha, hδ, h₁, pred⟩ := taper_prediction
  obtain ⟨B, hb, shift⟩ := taper_translation
  refine ⟨40000 * (3 * A + 2 * B), δ, by positivity, hδ, ?_⟩
  intro n L P hl he s R hs hd hE hR d H f
  obtain ⟨Z, mz, nz, err, trans⟩ := pred P hl he hs hd d
  have le := hd.trans h₁
  have pos := he.trans_le hE
  have w₁ := integrable_taper P (s ^ 2)
  have w₂ := taper_nonneg P (s ^ 2)
  have m := measurable_character (P.pinwheelCompletion_disjoint hl hl) d
  have unit := norm_character P.pinwheelCompletion d
  have bound (a : Point) (h : ‖a‖ ≤ 100 / s ^ 2) :
      (∫ z, taper P (s ^ 2) z * ‖H (z + a) - H z‖) ≤
        (3 * A + 2 * B) * (R ^ 2 * s) := by
    apply (swing_translation w₁ w₂ m unit mz nz a).trans
    have t := shift P hl (sq_pos_of_pos hs) (by nlinarith) a h
    have r : P.waste ≤ R ^ 2 * s := hE.trans (by nlinarith [mul_le_mul_of_nonneg_left hR pos.le])
    have r' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hE 2) (mul_pos ha hs).le
    linarith only [t, err, trans a h, r', mul_le_mul_of_nonneg_left r hb.le]
  obtain ⟨i, cost⟩ := integrated_swing (measurable_taper P _) w₁ w₂ m unit
    (by positivity : 0 ≤ 100 / s ^ 2) bound
  refine ⟨i, (mul_le_mul_of_nonneg_left cost (sq_nonneg _)).trans_eq ?_⟩
  field_simp
  ring

variable {n : ℕ} {L : ℝ}

def bandEnergy (P : Packing (Fin n) L L) (u : ℝ) (i : Fin n) : ℝ :=
  if (P.tile i).inclination ∈ Icc u (4 * u) then (P.tile i).inclination ^ 2 else 0

theorem band_density_le (P : Packing (Fin n) L L) {u C : ℝ} (hu : 0 < u) (hc : 0 < C)
    (S : Set Point) (z : Point)
    (obs : z ∉ S → ∀ i, z ∈ (P.tile i).openTile → (P.tile i).inclination ∈ Icc u (4 * u) →
      1 ≤ C * boxWaste P.pinwheelCompletion z (1000 / u) + u ^ 2 *
        (phaseSwing (horizontalCharacter P.pinwheelCompletion) z (100 / u) +
         phaseSwing (verticalCharacter P.pinwheelCompletion) z (100 / u))) :
    let H := fun d => phaseSwing (character P.pinwheelCompletion d) z (100 / u)
    P.weightDensity (bandEnergy P u) z ≤
      16 * u ^ 2 * (S.indicator (fun _ => 1) z + C * boxWaste P.pinwheelCompletion z (1000 / u)) +
        u ^ 2 * (taper P u z * H .horizontal + taper P u z * H .vertical) := by
  intro H
  let K := boxWaste P.pinwheelCompletion z (1000 / u)
  have k : 0 ≤ K := boxWaste_nonneg ..
  have n₀ : 0 ≤ S.indicator (fun _ => (1 : ℝ)) z := indicator_nonneg (by intros; norm_num) _
  have n₁ : 0 ≤ H .horizontal := phaseSwing_nonneg ..
  have n₂ : 0 ≤ H .vertical := phaseSwing_nonneg ..
  have t := taper_nonneg P u z
  have nn : 0 ≤ 16 * u ^ 2 * (S.indicator (fun _ => 1) z + C * K) +
      u ^ 2 * (taper P u z * H .horizontal + taper P u z * H .vertical) := by positivity
  by_cases h : ∃ i, z ∈ (P.tile i).openTile
  · obtain ⟨i, hi⟩ := h
    rw [P.weightDensity_of_mem _ hi, bandEnergy]
    split
    · rename_i band
      have ht := taper_mem P hi band.2
      have high : (P.tile i).inclination ^ 2 ≤ 16 * u ^ 2 :=
        (pow_le_pow_left₀ (P.tile i).inclination_nonneg band.2 2).trans_eq (by ring)
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz]
        apply high.trans
        exact le_add_of_le_of_nonneg
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (mul_nonneg hc.le k)))
          (by positivity)
      · have low : 1 ≤ C * K + u ^ 2 * (H .horizontal + H .vertical) := obs hz i hi band
        rw [indicator_of_notMem hz, zero_add, ht]
        have step := mul_le_mul_of_nonneg_left low (sq_nonneg (P.tile i).inclination)
        unfold K at step k
        linarith only [step, mul_le_mul_of_nonneg_right high (mul_nonneg hc.le k)]
    · exact nn
  · rw [P.weightDensity_of_outside _ (not_exists.mp h)]
    exact nn

end SquarePacking.WastedSpace.SharpWaste
