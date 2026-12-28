module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MiddleSection
import Mathlib.Tactic.Linarith

/-! # From one local waste estimate to simultaneous starting sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- Pick one unit phase and an ordinary middle section per panel.
Use any measurable observation region V as in (10). For
example the sets G can avoid null exceptional sets of levels. -/
theorem return_sections {ι : Type*} {n : ℕ} {L γ R M e α ε T A K W d : ℝ}
    {P : Packing (Fin n) L L} {H : Finset (Fin n)}
    (hl : 0 ≤ L) (pos : 0 < |γ|) (angle : |γ| ≤ 1 / 20)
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
    {V : Set Point} (mv : MeasurableSet V) (sub : ∀ i ∈ I, (Q i).outer ⊆ V)
    (nk : 0 ≤ K) (nw : 0 ≤ W) (nr : 0 ≤ R)
    (count : ∀ z ∈ V, z ∉ ⋃ j, (P.pinwheelCompletion j).closedTile → overlapAt I Q z ≤ K)
    (waste : volume (V ∩ (⋃ j, (P.pinwheelCompletion j).closedTile)ᶜ) ≤ ENNReal.ofReal W)
    (enough : R * (K * W) ≤ lineThreshold γ * (ε ^ 3 * T))
    (a b l u : ι → ℝ) (G : ι → Set ℝ)
    (target : ∀ i ∈ I, (Q i).target = Icc (a i) (b i) ×ˢ Icc (l i) (u i))
    (pd : 0 < d) (inside : ∀ i ∈ I, G i ⊆ Icc (l i) (u i))
    (size : ∀ i ∈ I, d ≤ volume.real (G i)) :
    ∃ (w : ι → ℂ) (y : ι → ℝ), (∀ i ∈ I, ‖w i‖ = 1) ∧ (∀ i ∈ I, y i ∈ G i) ∧
      (∑ i ∈ I, ∫ z in (Q i).target, affineError P.tile (highFrame γ) (w i) z) ≤
        (16485 * A + 202) * ε * T ∧
      d * (∑ i ∈ I, ∫ x in Icc (a i) (b i), affineError P.tile (highFrame γ) (w i) (x, y i)) ≤
        (16485 * A + 202) * ε * T := by
  have paid := patch_waste I Q fits mv sub nk nw count waste
  obtain ⟨w,unit,cost⟩ := lock_small hl pos angle high low pm pe tol tiny small shift I Q E
    fits me fe flat area bad ((mul_le_mul_of_nonneg_left paid nr).trans enough)
  have mid : (∑ i ∈ I, ∫ z in Icc (a i) (b i) ×ˢ Icc (l i) (u i),
      affineError P.tile (highFrame γ) (w i) z) ≤ (16485 * A + 202) * ε * T := by
    apply le_trans _ cost
    apply Finset.sum_le_sum
    intro i hi
    rw [target i hi]
  obtain ⟨y,ok,trace⟩ := middle_sections I a b l u G pd inside size mid
  exact ⟨w,y,unit,ok,cost,trace⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
