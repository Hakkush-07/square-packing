module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PatchPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The summed rectangle estimate for the returning phase -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} {n : ℕ} {L γ R M e α ε : ℝ}
    {P : Packing (Fin n) L L} {H : Finset (Fin n)}

/-- Finite form of (14). The chosen patches can depend on the packing.
The three prices are areas of the enlargements, areas missing the high
or flat tests and the summed uncovered area from (10). -/
theorem lock_rectangles (hl : 0 ≤ L) (pos : 0 < |γ|) (angle : |γ| ≤ 1 / 20)
    (high : ∀ i ∈ H, (P.tile i).signedAngle = γ)
    (low : ∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2)
    (pm : 0 < M) (pe : 0 < e) (tol : 0 < ε) (tiny : ε ≤ 1 / 32)
    (small : α ≤ 2 * ε ^ 4) (shift : halfHeight γ ≤ M / e)
    (I : Finset ι) (Q : ι → PhasePatch) (E : ι → Set Point)
    (fits : ∀ i ∈ I, (Q i).Fits L γ R (M / e))
    (me : ∀ i ∈ I, MeasurableSet (E i)) (fe : ∀ i ∈ I, volume (E i) ≠ ∞)
    (flat : ∀ i ∈ I, ∀ z ∈ (Q i).outer, z ∉ E i → horizontalFlat P.pinwheelCompletion M e α z) :
    ∃ w : ι → ℂ, (∀ i ∈ I, ‖w i‖ = 1) ∧
    ε ^ 2 * (∑ i ∈ I, ∫ z in (Q i).target, affineError P.tile (highFrame γ) (w i) z) ≤
      16485 * ε ^ 3 * (∑ i ∈ I, volume.real (Q i).outer) +
      2 * (∑ i ∈ I, (volume.real (offHigh P.tile H (Q i).outer) + volume.real (E i))) +
      200 * R / lineThreshold γ * ∑ i ∈ I, volume.real ((Q i).holes P) := by
  choose! w hw step using fun i hi => (fits i hi).price hl pos angle high low
    (me i hi) (fe i hi) pm pe tol tiny small shift (flat i hi)
  refine ⟨w,hw,?_⟩
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum step

/-- Uniform small-error criterion. T is the reference area (Rw in
the draft). Take ε small first. No individual patch must pass a test
on its own waste or its own proportion of low material. -/
theorem lock_small {T A : ℝ} (hl : 0 ≤ L) (pos : 0 < |γ|) (angle : |γ| ≤ 1 / 20)
    (high : ∀ i ∈ H, (P.tile i).signedAngle = γ)
    (low : ∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2)
    (pm : 0 < M) (pe : 0 < e) (tol : 0 < ε) (tiny : ε ≤ 1 / 32)
    (small : α ≤ 2 * ε ^ 4) (shift : halfHeight γ ≤ M / e)
    (I : Finset ι) (Q : ι → PhasePatch) (E : ι → Set Point)
    (fits : ∀ i ∈ I, (Q i).Fits L γ R (M / e))
    (me : ∀ i ∈ I, MeasurableSet (E i)) (fe : ∀ i ∈ I, volume (E i) ≠ ∞)
    (flat : ∀ i ∈ I, ∀ z ∈ (Q i).outer, z ∉ E i → horizontalFlat P.pinwheelCompletion M e α z)
    (area : (∑ i ∈ I, volume.real (Q i).outer) ≤ A * T)
    (bad : (∑ i ∈ I, (volume.real (offHigh P.tile H (Q i).outer) + volume.real (E i))) ≤
      ε ^ 3 * T)
    (waste : R * (∑ i ∈ I, volume.real ((Q i).holes P)) ≤ lineThreshold γ * (ε ^ 3 * T)) :
    ∃ w : ι → ℂ, (∀ i ∈ I, ‖w i‖ = 1) ∧
      (∑ i ∈ I, ∫ z in (Q i).target, affineError P.tile (highFrame γ) (w i) z) ≤
        (16485 * A + 202) * ε * T := by
  obtain ⟨w,hw,cost⟩ := lock_rectangles hl pos angle high low pm pe tol tiny small shift
    I Q E fits me fe flat
  refine ⟨w,hw,?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos tol)
  apply cost.trans
  have bound : 200 * R / lineThreshold γ * (∑ i ∈ I, volume.real ((Q i).holes P)) ≤
      200 * (ε ^ 3 * T) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (threshold_pos pos)]
    linarith only [waste]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left area
    (by positivity : 0 ≤ 16485 * ε ^ 3)) (mul_le_mul_of_nonneg_left bad
      (by norm_num : (0 : ℝ) ≤ 2))) bound).trans_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste.Gap
