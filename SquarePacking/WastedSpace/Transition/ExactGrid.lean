module

public import SquarePacking.WastedSpace.Transition.Stability
public import SquarePacking.WastedSpace.TiltScales.OffSlit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Excluding even one extra tile below the crossover -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Filter FourAngles
open scoped Topology

/-- The obstruction has a fixed positive price in units of k^(3/5)
throughout the critical range. The area inequality rules out r = 0. -/
theorem extra_cost :
    ∃ d > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ}, k ^ 2 < n →
    0 ≤ r → r * (k : ℝ) ^ (2 / 5 : ℝ) ≤ sideCoefficient →
    ∀ P : Packing (Fin n) (k + r) (k + r),
      d ≤ AboveInt.nonSlitWaste P r / (k : ℝ) ^ (3 / 5 : ℝ) := by
  obtain ⟨η,hη,obstruction⟩ := TiltScales.off_slit_obstruction
  have pa : 0 < sideCoefficient := by unfold sideCoefficient; positivity
  refine ⟨η / sideCoefficient ^ (3 / 2 : ℝ),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,shift_regime sideCoefficient hη] with k hk shift
  intro n r extra hr size P
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have pr : 0 < r := by
    rcases hr.eq_or_lt with eq | pos
    · subst r
      have card := P.card_le_area (by positivity) (by positivity)
      rw [Fintype.card_fin,add_zero,← sq] at card
      exact (extra.not_ge (by exact_mod_cast card)).elim
    exact pos
  obtain ⟨tiny,cubic⟩ := shift r hr size
  have pay := obstruction hk extra pr tiny cubic P
  have factor := Real.rpow_le_rpow (by positivity) size (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [Real.mul_rpow hr (by positivity),← Real.rpow_mul kp.le,
    show (2 / 5 : ℝ) * (3 / 2) = 3 / 5 by norm_num] at factor
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right pay
      (by positivity : 0 ≤ (k : ℝ) ^ (3 / 5 : ℝ)),
    mul_le_mul_of_nonneg_right factor
      (show 0 ≤ AboveInt.nonSlitWaste P r from ENNReal.toReal_nonneg)]

/-- Uniform exact capacity and waste below any fixed subcritical bound. -/
theorem exact_grid {b : ℝ} (hb : b < sideCoefficient) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r * (k : ℝ) ^ (2 / 5 : ℝ) ≤ b →
      packingNumber (k + r) (k + r) = k ^ 2 ∧ minimumWaste (k + r) = 2 * k * r + r ^ 2 := by
  obtain ⟨d,pd,price⟩ := extra_cost
  obtain ⟨δ,pδ,stable⟩ := off_slit_stability hb (half_pos pd)
  filter_upwards [eventually_ge_atTop 1,price,stable,shift_regime b zero_lt_one]
    with k hk cost close shift
  intro r hr size
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have pos : 0 ≤ (k : ℝ) + r := by positivity
  have count : packingNumber (k + r) (k + r) = k ^ 2 := by
    apply le_antisymm
    · by_contra! extra
      obtain ⟨P⟩ := packingNumber_attained (k + r) (k + r)
      have few : (k : ℝ) ^ 2 + 1 ≤ packingNumber (k + r) (k + r) :=
        by exact_mod_cast Nat.succ_le_of_lt extra
      have low : P.waste / (k : ℝ) ^ (3 / 5 : ℝ) ≤ 2 * (r * (k : ℝ) ^ (2 / 5 : ℝ)) := by
        rw [div_le_iff₀ (by positivity), grid_scale hk, Packing.waste, Fintype.card_fin]
        linarith only [few,pow_le_one₀ hr (shift r hr size).1 (n := 2)]
      have upper := close hr size P (low.trans (le_add_of_nonneg_right pδ.le))
      exact (half_lt_self pd).not_ge ((cost extra hr (size.trans hb.le) P).trans upper)
    have le : (k : ℝ) ≤ k + r := le_add_of_nonneg_right hr
    simpa [sq] using packingNumber_mono pos pos le le
  refine ⟨count,?_⟩
  unfold minimumWaste
  rw [count]
  push_cast
  ring

end SquarePacking.WastedSpace.Transition
