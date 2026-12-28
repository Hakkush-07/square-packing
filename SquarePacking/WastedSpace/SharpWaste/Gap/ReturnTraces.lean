module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SweptOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A summed trace estimate with one phase per rectangle -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

/-- Take the phases and heights from `return_sections`. The masks E may
be chosen after the heights. The starting labels are those on the chosen
sections, while the final integrals use physical abscissas. -/
theorem return_traces {ι : Type*} :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L γ δ t₀ K d B : ℝ}
      {P : Packing (Fin n) L L} {H : Finset (Fin n)},
      0 ≤ L → 0 < |γ| → |γ| ≤ 1 / 20 → |γ| ≤ δ / 2 → δ ≤ slopeCutoffAngle →
      (∀ i ∈ H, (P.tile i).signedAngle = γ) →
      (∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2) →
      ∀ (I : Finset ι) (a b l r c s : ι → ℝ) (E : ι → Set ℝ) (w : ι → ℂ)
        (F : ∀ i, TransverseFlow (returnVelocity P δ) (s i))
        (G : TransverseFlow (TransportDirection.horizontal.sectionVelocity
          (capVelocity P.pinwheelCompletion δ)) t₀),
      (∀ i ∈ I, a i ≤ b i) → (∀ i ∈ I, l i + 2 ≤ r i) →
      (∀ i ∈ I, s i ∈ Icc (l i) (r i)) →
      (∀ i ∈ I, ∀ t ∈ Icc (l i) (r i), (F i).position t (a i) + 3 ≤ (F i).position t (b i)) →
      let S := fun i => sweptRegion (F i) (a i) (b i) (l i) (r i)
      (∀ i ∈ I, S i ⊆ rect L L) →
      (∀ p, (∑ i ∈ I, (S i).indicator (fun _ => (1 : ℝ)) p) ≤ K) →
      (∀ i ∈ I, MeasurableSet (E i)) →
      (∀ i ∈ I, ∀ x ∈ E i, G.position x (c i) ∈ Icc (l i) (r i)) →
      (∀ i ∈ I, ∀ x ∈ E i, crossingLabel G (F i) (c i) x ∈ Icc (a i) (b i)) →
      (∀ i ∈ I, ‖w i‖ = 1) → 0 < d →
      let f := fun i => affineError P.tile (highFrame γ) (w i)
      d * (∑ i ∈ I, ∫ y in Icc (a i) (b i), f i (y,s i)) ≤ B →
      (∑ i ∈ I, ∫ x in E i, f i (x,G.position x (c i))) ≤ B / d +
        C * (K * P.waste) + 36 * π * γ ^ 2 * ∑ i ∈ I, volume.real (offHigh P.tile H (S i)) := by
  obtain ⟨A,ha,trace⟩ := return_trace
  refine ⟨A * (diskArea 200).toReal + 1,by positivity,?_⟩
  intro n L γ δ t₀ K d B P H hl pos angle cap hs high low I a b l r c s E w F G ab time anchor
    wide S board count me ends labels unit pd f start
  have each (i) (hi : i ∈ I) := trace hl pos angle cap hs high low (F i) G
    (ab i hi) (time i hi) (anchor i hi) (wide i hi) (board i hi) (me i hi)
    (ends i hi) (labels i hi) (unit i hi)
  have cost := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at cost
  have pay := swept_overlap P hl I F a b l r ab
    (fun i hi => (anchor i hi).1.trans (anchor i hi).2) count
  have nk : 0 ≤ K := le_trans (Finset.sum_nonneg (fun _ _ =>
    indicator_nonneg (fun _ _ => zero_le_one) _)) (count 0)
  apply cost.trans
  refine add_le_add (add_le_add ((le_div_iff₀' pd).mpr start) ?_) le_rfl
  apply (mul_le_mul_of_nonneg_left pay ha.le).trans
  rw [add_mul,one_mul]
  exact le_add_of_le_of_nonneg (by ring_nf; exact le_rfl) (mul_nonneg nk (P.waste_nonneg hl hl))

end SquarePacking.WastedSpace.SharpWaste.Gap
