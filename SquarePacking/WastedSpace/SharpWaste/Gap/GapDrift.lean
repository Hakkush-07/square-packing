module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OffEnds
import Mathlib.Tactic.Linarith

/-! # Drift of the full phase across the omitted strips -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

theorem TransversePair.carry_image (h : TransversePair F G) (a b : ℝ)
    {X : Set ℝ} (mx : MeasurableSet X) : MeasurableSet (carryX F G a b '' X) := by
  have inv (a b x) : carryX F G a b (carryX F G b a x) = x := by
    simp only [carryX,Function.comp_apply,h.leaf_label,h.leaf_inverse]
  have eq : carryX F G a b '' X = carryX F G b a ⁻¹' X := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [mem_preimage,inv]
    exact fun hx => ⟨_,hx,inv a b x⟩
  rw [eq]
  exact ((h.x_continuous a).comp (h.crossing_continuous b)).measurable mx

open Real

/-- On a missing strip use the derivative of the full source. Control
the ends with low observations or pay the selected widths directly. -/
theorem gap_drift {n : ℕ} {L δ σ γ : ℝ} {P : Packing (Fin n) L L}
    {F : TransverseFlow (returnVelocity P δ) s} (h : TransversePair F G)
    (shape : PhaseAngles P δ σ γ) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    {I : Finset ℕ} {a b : ℕ → ℝ} (ord : SeparatedSteps I a b)
    {l : ℝ} (μ : Measure Point) [IsProbabilityMeasure μ]
    (support : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) l ×ˢ Icc (0 : ℝ) l)
    {A X : ℕ → Set ℝ} (ma : ∀ i ∈ I, MeasurableSet (A i)) (mx : ∀ i ∈ I, MeasurableSet (X i))
    (padded : ∀ i ∈ I, ∀ x ∈ A i, ∀ t ∈ Icc 0 l, x + t ∈ X i)
    {Y : Set Point} (my : MeasurableSet Y)
    (cover : ∀ i ∈ I, ∀ y, leafX F G (a i) y ∈ X i →
      ∀ t ∈ uIoc (leafTime F G (a i) y) (leafTime F G (b i) y), (F.sectionPath y t).swap ∈ Y)
    {V : ℝ≥0∞} (cost : phaseVariation (phaseSource P γ δ) Y ≤ V)
    {e f : ℕ → ℝ≥0∞} (start : ∀ i ∈ I, OffEnd P G δ σ (a i) (X i) (e i))
    (stop : ∀ i ∈ I, OffEnd P G δ σ (b i) (carryX F G (a i) (b i) '' X i) (f i)) :
    let q := phaseSource P γ δ
    (∑ i ∈ I, ∫⁻ z in A i, meanTurn (physicalTurns F G q (a i) (b i)) μ z) ≤
      driftPrice (returnVelocity P δ) I A X l (4 * |γ|) (48 * |γ| ^ 2 * σ) V
        (ENNReal.ofReal (80 * |γ| ^ 3) * ∑ i ∈ I, (e i + f i)) := by
  intro q
  have ps := shape.1
  have hp := (ps.trans_le shape.2.1).trans_le shape.single.1
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have slow (z) : |w z| ≤ 4 * |γ| := by
    rw [← neg_eq_iff_eq_neg.mpr (h.normal z),abs_neg]
    simpa only [returnVelocity,TransportDirection.sectionVelocity,abs_neg] using
      shape.slow hl hs δ (.inl rfl) z.swap
  have rg : ContDiff ℝ 1 q := phase_source_regular hl hp cap
  have nb : 0 ≤ 48 * |γ| ^ 2 * σ := by positivity
  apply (window_drift h rg ord slow nb μ support ma mx padded my cover cost).trans
  unfold driftPrice
  apply mul_le_mul_right
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_add]
  exact add_le_add ((start i hi).excess shape hl hs slow (mx i hi))
    ((stop i hi).excess shape hl hs slow (h.carry_image _ _ (mx i hi)))

end SquarePacking.WastedSpace.SharpWaste.Gap
