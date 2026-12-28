module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnMargin
import Mathlib.Tactic.Linarith

/-! # A trace criterion on fixed physical boxes -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

/-- The trace consequence of the middle-section estimate. All geometric
conditions refer to fixed boxes, the chosen end leaves and their masks.
There is no condition on the vertical flows or their Jacobians. -/
theorem return_boxes {ι : Type*} :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L γ δ t₀ K d B : ℝ}
      {P : Packing (Fin n) L L} {H : Finset (Fin n)},
      0 ≤ L → 0 < |γ| → |γ| ≤ 1 / 20 → |γ| ≤ δ / 2 → δ ≤ slopeCutoffAngle →
      (∀ i ∈ H, (P.tile i).signedAngle = γ) →
      (∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2) →
      ∀ (I : Finset ι) (a b l r m c s : ι → ℝ) (E : ι → Set ℝ) (w : ι → ℂ)
        (G : TransverseFlow (TransportDirection.horizontal.sectionVelocity
          (capVelocity P.pinwheelCompletion δ)) t₀),
      (∀ i ∈ I, l i + 2 ≤ r i) → (∀ i ∈ I, s i ∈ Icc (l i) (r i)) →
      (∀ i ∈ I, 4 * |γ| * (r i - l i) ≤ m i) → (∀ i ∈ I, a i + 2 * m i + 3 ≤ b i) →
      let Q := fun i => returnBox (a i) (b i) (l i) (r i) (m i)
      (∀ i ∈ I, Q i ⊆ rect L L) →
      (∀ p, (∑ i ∈ I, (Q i).indicator (fun _ => (1 : ℝ)) p) ≤ K) →
      (∀ i ∈ I, MeasurableSet (E i)) → (∀ i ∈ I, E i ⊆ Icc (a i + m i) (b i - m i)) →
      (∀ i ∈ I, ∀ x ∈ E i, G.position x (c i) ∈ Icc (l i) (r i)) →
      (∀ i ∈ I, ‖w i‖ = 1) → 0 < d →
      let f := fun i => affineError P.tile (highFrame γ) (w i)
      d * (∑ i ∈ I, ∫ y in Icc (a i) (b i), f i (y,s i)) ≤ B →
      (∑ i ∈ I, ∫ x in E i, f i (x,G.position x (c i))) ≤ B / d +
        C * (K * P.waste) + 36 * π * γ ^ 2 * ∑ i ∈ I, volume.real (offHigh P.tile H (Q i)) := by
  obtain ⟨C,hc,traces⟩ := return_traces (ι := ι)
  refine ⟨C,hc,?_⟩
  intro n L γ δ t₀ K d B P H hl pos angle cap hs high low I a b l r m c s E w G time anchor
    room wide Q board overlap me inner ends unit pd f start
  obtain ⟨_,_,flow⟩ := packing_flow
  have pd' : 0 < δ := by linarith
  have hs' : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have existsF := (flow _ (P.pinwheelCompletion_disjoint hl hl) pd' hs' .vertical).2.2
  let F (i) : TransverseFlow (returnVelocity P δ) (s i) := (existsF (s i)).some
  let S := fun i => sweptRegion (F i) (a i) (b i) (l i) (r i)
  have speed := return_speed hl pos (show |γ| ≤ δ by linarith) hs' high low
  have fit (i) (hi : i ∈ I) := return_margin (F i) speed (anchor i hi) (room i hi) (wide i hi)
  have sub (i) (hi : i ∈ I) : S i ⊆ Q i := (fit i hi).2.2.1
  have count (p) : (∑ i ∈ I, (S i).indicator (fun _ => (1 : ℝ)) p) ≤ K := by
    apply le_trans _ (overlap p)
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : p ∈ S i
    · rw [indicator_of_mem h,indicator_of_mem (sub i hi h)]
    rw [indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have labels (i) (hi : i ∈ I) (x) (hx : x ∈ E i) :=
    (fit i hi).2.2.2 x (inner i hi hx) _ (ends i hi x hx)
  have estimate := traces hl pos angle cap hs high low I a b l r c s E w F G
    (fun i hi => (fit i hi).1) time anchor (fun i hi => (fit i hi).2.1)
    (fun i hi => (sub i hi).trans (board i hi)) count me ends labels unit pd start
  apply estimate.trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity))
  intro i hi
  refine measureReal_mono (sdiff_subset_sdiff_left (sub i hi)) ?_
  apply measure_ne_top_of_subset (sdiff_subset.trans (board i hi))
  rw [Packing.volume_rect hl]
  exact ENNReal.ofReal_ne_top

end SquarePacking.WastedSpace.SharpWaste.Gap
