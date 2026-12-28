module

public import SquarePacking.WastedSpace.SharpWaste.Gap.EndCharges
import Mathlib.Tactic.Linarith

/-! # Accumulated phase variation with explicit endpoint and distortion payments -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

def driftPrice (v : Point → ℝ) (I : Finset ℕ) (A X : ℕ → Set ℝ)
    (l M B : ℝ) (V E : ℝ≥0∞) :=
  ENNReal.ofReal l * (V + (E + ENNReal.ofReal B *
    (ENNReal.ofReal (2 * M ^ 2) * (∑ i ∈ I, volume (X i)) + ∫⁻ t, lineFlux v t)) +
      ENNReal.ofReal (2 * B) * ∑ i ∈ I, volume (A i))

theorem window_drift (h : TransversePair F G) (hg : ContDiff ℝ 1 g)
    {I : Finset ℕ} {a b : ℕ → ℝ} (ord : SeparatedSteps I a b)
    {l B M : ℝ} (slow : ∀ z, |w z| ≤ M) (nb : 0 ≤ B)
    (μ : Measure Point) [IsProbabilityMeasure μ]
    (support : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) l ×ˢ Icc (0 : ℝ) l)
    {A X : ℕ → Set ℝ} (ma : ∀ i ∈ I, MeasurableSet (A i)) (mx : ∀ i ∈ I, MeasurableSet (X i))
    (padded : ∀ i ∈ I, ∀ x ∈ A i, ∀ t ∈ Icc 0 l, x + t ∈ X i)
    {Y : Set Point} (my : MeasurableSet Y)
    (cover : ∀ i ∈ I, ∀ y, leafX F G (a i) y ∈ X i →
      ∀ t ∈ uIoc (leafTime F G (a i) y) (leafTime F G (b i) y), (F.sectionPath y t).swap ∈ Y)
    {V : ℝ≥0∞} (cost : phaseVariation g Y ≤ V) :
    (∑ i ∈ I, ∫⁻ x in A i, meanTurn (physicalTurns F G g (a i) (b i)) μ x) ≤
      driftPrice v I A X l M B V (∑ i ∈ I, endpointCost F G g B (a i) (b i) (X i)) :=
  (turn_budget h hg ord nb μ support ma mx padded my cover).trans
    (mul_le_mul_right (add_le_add (add_le_add cost (end_budget h hg slow B ord mx)) le_rfl) _)

open Real FourAngles

variable {n : ℕ} {L δ p γ H ε q D u e ρ : ℝ} {P : Packing (Fin n) L L}

theorem PhaseBand.low_drift (band : PhaseBand P ρ H ε γ) (hl : 0 ≤ L)
    {positive : Bool}
    (board : ClockBoard P δ p (rootScale L) (optimizer ρ) ρ q D u e positive)
    (small : 4 * p ≤ 1 / (rootScale L) ^ 2)
    {F : TransverseFlow (returnVelocity P δ) s} (h : TransversePair F G)
    {I : Finset ℕ} {a b : ℕ → ℝ} (ord : SeparatedSteps I a b)
    {l : ℝ} (μ : Measure Point) [IsProbabilityMeasure μ]
    (support : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) l ×ˢ Icc (0 : ℝ) l)
    {A X : ℕ → Set ℝ} (ma : ∀ i ∈ I, MeasurableSet (A i)) (mx : ∀ i ∈ I, MeasurableSet (X i))
    (padded : ∀ i ∈ I, ∀ x ∈ A i, ∀ t ∈ Icc 0 l, x + t ∈ X i)
    (c : ℝ)
    (cover : ∀ i ∈ I, ∀ y, leafX F G (a i) y ∈ X i →
      ∀ t ∈ uIoc (leafTime F G (a i) y) (leafTime F G (b i) y),
        |t - c| ≤ H * (rootScale L) ^ 24) :
    let x := rootScale L
    let d := optimizer ρ
    let R := √(2 * d)
    let low := phaseSource P γ (4 * d / x ^ 12)
    (∑ i ∈ I, ∫⁻ z in A i, meanTurn (physicalTurns F G low (a i) (b i)) μ z) ≤
      driftPrice (returnVelocity P δ) I A X l (4 * p) (4 * p * (48 * R * d / x ^ 18))
        (ENNReal.ofReal (10 * R * ε * x ^ 12)) 0 := by
  intro x d R low
  obtain ⟨eq,shape,size,cheap⟩ := band board small
  have hs := board.cut.2
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have slow (z) : |w z| ≤ 4 * p := by
    have vel := shape.slow hl hs δ (.inl rfl) z.swap
    rw [eq] at vel
    rw [← neg_eq_iff_eq_neg.mpr (h.normal z),abs_neg]
    simpa only [returnVelocity,TransportDirection.sectionVelocity,abs_neg] using vel
  have cut := shape.2.1.trans (shape.single.1.trans cap)
  have rg : ContDiff ℝ 1 low := phase_source_regular hl shape.1 cut
  have nb := mul_nonneg ((abs_nonneg _).trans (slow 0)) ((abs_nonneg _).trans (size 0))
  have my : MeasurableSet {z : Point | |z.1 - c| ≤ H * x ^ 24} :=
    measurableSet_le (measurable_fst.sub measurable_const).norm measurable_const
  have t := window_drift h rg ord slow nb μ support ma mx padded my cover (cheap c)
  have zero := endpoint_zero (F := F) (G := G) (g := low) slow size
  simpa only [zero,Finset.sum_const_zero] using t

end SquarePacking.WastedSpace.SharpWaste.Gap
