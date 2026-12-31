module

public import SquarePacking.SquareCovering.Sharp.Straight
public import SquarePacking.SquareCovering.Sharp.LocalMass
import Mathlib.Tactic.Linarith

/-! # Straight sections measured with a local angular error -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

/-- On any section where the observed angle (for example, a smoothed
field below its cutoff) is within M times the local mass of the actual
inclination, the same lower bound holds. The exceptional set does not
depend on the choice of such a field. -/
theorem local_straight_energy (r : ℝ) {M ε : ℝ} (hm : 0 ≤ M) (pe : 0 < ε) :
    ∃ T ≥ (1 : ℝ), ∀ {L : ℝ}, 10 ^ 80 ≤ L → T ≤ (⌈L⌉₊ - L) * L ^ (5 / 8 : ℝ) →
      ∀ {t : Fin (number ⊤ L) → UnitSquare}, Covers t (rect L L) →
        Straight t L ε (fun p => M * (localMass t L r p).toReal) := by
  let D := 1 + M * (diskArea r).toReal
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  obtain ⟨T, ht, bound⟩ := straight_energy
    (one_le_mul_of_one_le_of_one_le hd (by norm_num : (1 : ℝ) ≤ 3000000000000)) pe
  refine ⟨T, ht, fun {L} large far {t} c => ?_⟩
  have hl : 1 ≤ L := by linarith only [large]
  have hp := zero_le_one.trans hl
  have a := (measurable_localMass t L r).aemeasurable (μ := volume)
  have int := integrable_toReal_of_lintegral_ne_top a (by
    rw [mass_integral c hp]
    exact ENNReal.mul_ne_top (diskArea_ne_top _) ENNReal.ofReal_ne_top)
  apply bound hl far c (fun p => by positivity) (int.const_mul _)
  rw [integral_const_mul, integral_toReal a
    (ae_of_all _ fun p => (localMass_ne_top t L r p).lt_top), mass_integral c hp,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (area_le_number le_top hp))]
  have h := mul_le_mul_of_nonneg_left (profile_upper large) (zero_le_one.trans hd)
  unfold D at h ⊢
  unfold excess at h
  linarith only [h]

end SquarePacking.SquareCovering.Sharp
