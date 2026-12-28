module

public import SquarePacking.WastedSpace.SharpWaste.Gap.WindowResidual
public import SquarePacking.WastedSpace.SharpWaste.Gap.RebaseTurns
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total physical phase error on fixed boxes with bounded overlap -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Real

/-- All costs are in physical abscissas. Both leaves can be curved and
in either order. The same error covers the smooth and binary predictions.
Only the boxes themselves require bounded overlap. -/
theorem phase_boxes {ι : Type*} :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L γ δ σ s r K : ℝ}
      {P : Packing (Fin n) L L} {w : Point → ℝ}
      {F : TransverseFlow (returnVelocity P δ) s} {G : TransverseFlow w r},
    0 ≤ L → δ ≤ slopeCutoffAngle → PhaseAngles P δ σ γ → TransversePair F G →
    ∀ (I : Finset ι) (a b l u m c d : ι → ℝ) (X : ι → Set ℝ),
    (∀ i ∈ I, l i + 2 ≤ u i) → (∀ i ∈ I, 4 * |γ| * (u i - l i) ≤ m i) →
    (∀ i ∈ I, a i + 2 * m i + 3 ≤ b i) →
    let Q := fun i => returnBox (a i) (b i) (l i) (u i) (m i)
    (∀ i ∈ I, Q i ⊆ rect L L) →
    (∀ z, (∑ i ∈ I, (Q i).indicator (fun _ => (1 : ℝ)) z) ≤ K) →
    (∀ i ∈ I, MeasurableSet (X i)) →
    (∀ i ∈ I, X i ⊆ Icc (a i + m i) (b i - m i)) →
    (∀ i ∈ I, ∀ x ∈ X i, G.position x (c i) ∈ Icc (l i) (u i)) →
    (∀ i ∈ I, ∀ x ∈ X i, G.position (carryX F G (c i) (d i) x) (d i) ∈ Icc (l i) (u i)) →
    ∃ E : ι → ℝ → ℝ≥0∞,
      (∀ i ∈ I, Measurable (E i) ∧ PhysicalResidual F G σ γ (c i) (d i) (X i) (E i)) ∧
      (∑ i ∈ I, ∫⁻ x in X i, E i x) ≤ ENNReal.ofReal (C * K * P.waste) := by
  obtain ⟨A,pa,window⟩ := phase_window
  obtain ⟨B,pb,area⟩ := source_area
  refine ⟨A * (diskArea 200).toReal + 2 * π * (2 * B),by positivity,?_⟩
  intro n L γ δ σ s r K P w F G hl hs shape pair I a b l u m c d X time room wide Q
    board overlap mx inner start stop
  let V (i) := rebase F (l i)
  let S := fun i => sweptRegion (V i) (a i) (b i) (l i) (u i)
  have lr (i) (hi : i ∈ I) : l i ≤ u i := by linarith [time i hi]
  have speed (z) : |returnVelocity P δ z| ≤ 4 * |γ| := by
    simpa only [returnVelocity,TransportDirection.sectionVelocity,abs_neg] using
      shape.slow hl hs δ (.inl rfl) z
  have fit (i) (hi : i ∈ I) := return_margin (V i) speed (left_mem_Icc.mpr (lr i hi))
    (room i hi) (wide i hi)
  have sub (i) (hi : i ∈ I) : S i ⊆ Q i := (fit i hi).2.2.1
  have count (p) : (∑ i ∈ I, (S i).indicator (fun _ => (1 : ℝ)) p) ≤ K := by
    apply le_trans _ (overlap p)
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : p ∈ S i
    · rw [indicator_of_mem h,indicator_of_mem (sub i hi h)]
    rw [indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have labels (i) (hi : i ∈ I) (x) (hx : x ∈ X i) :=
    (fit i hi).2.2.2 x (inner i hi hx) _ (start i hi x hx)
  have ends (i) (hi : i ∈ I) (x) (hx : x ∈ X i) :
      G.position (carryX (V i) G (c i) (d i) x) (d i) ∈ Icc (l i) (u i) := by
    rw [show V i = rebase F (l i) from rfl,pair.rebase_carry]
    exact stop i hi x hx
  choose! E me est price using fun i hi => window hl hs shape (pair.rebased (l i))
    (fit i hi).1 (time i hi) (left_mem_Icc.mpr (lr i hi)) (fit i hi).2.1
    (mx i hi) (labels i hi) (start i hi) (ends i hi)
  refine ⟨E,fun i hi => ⟨me i hi,(PhysicalResidual.rebase_iff pair _ _ _).mp (est i hi)⟩,?_⟩
  have hp := (shape.1.trans_le shape.2.1).trans_le shape.single.1
  have source := region_sum (measurableSet_Icc.prod measurableSet_Icc) I S
    (fun _ _ => measurable_sweptRegion ..) (fun i hi => (sub i hi).trans (board i hi))
    count (sourceError_measurable hl hp hs shape).ennreal_ofReal
  have total := source.trans (mul_le_mul_right (area P hl hp hs shape) _)
  have paid := swept_overlap P hl I V a b l u (fun i hi => (fit i hi).1) lr count
  have nn (i) (hi : i ∈ I) :
      0 ≤ Restart.swept (V i) (windowDensity P.pinwheelCompletion) (a i) (b i) (l i) (u i) :=
    swept_nonneg (V i) (fun _ => ENNReal.toReal_nonneg) _ _ (lr i hi)
  apply (Finset.sum_le_sum price).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg pa.le (nn i hi)),
    ← Finset.mul_sum]
  apply (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left paid pa.le))
    (mul_le_mul_right (mul_le_mul_right total _) _)).trans
  have nk : 0 ≤ K := (Finset.sum_nonneg (fun i _ =>
    indicator_nonneg (s := S i) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) 0)).trans (count 0)
  have nw := P.waste_nonneg hl hl
  rw [show (A * (diskArea 200).toReal + 2 * π * (2 * B)) * K * P.waste =
      A * (K * ((diskArea 200).toReal * P.waste)) + 2 * π * (2 * (K * (B * P.waste))) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul nk,ENNReal.ofReal_mul (show 0 ≤ 2 * π by positivity),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),ENNReal.ofReal_ofNat,le_refl]

end SquarePacking.WastedSpace.SharpWaste.Gap
