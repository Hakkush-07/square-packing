module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TurnWindows
import Mathlib.Tactic.Ring

/-! # A single derivative payment for all the transported averaging windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

/-- The mean pair distance of the accumulated corrections. -/
def meanTurn (Q : ℝ → ℝ) (μ : Measure Point) (x : ℝ) :=
  ∫⁻ z, ENNReal.ofReal |Q (x + z.1) - Q (x + z.2)| ∂μ

/-- The estimate (20) on any separated subfamily. In particular, a
missing strip has no cost proportional to its duration. Only the end
charges see the selected windows. -/
theorem turn_budget (h : TransversePair F G) (hg : ContDiff ℝ 1 g)
    {I : Finset ℕ} {a b : ℕ → ℝ} (ord : SeparatedSteps I a b)
    {l B : ℝ} (nb : 0 ≤ B) (μ : Measure Point) [IsProbabilityMeasure μ]
    (support : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) l ×ˢ Icc (0 : ℝ) l)
    {A X : ℕ → Set ℝ} (ma : ∀ i ∈ I, MeasurableSet (A i)) (mx : ∀ i ∈ I, MeasurableSet (X i))
    (padded : ∀ i ∈ I, ∀ x ∈ A i, ∀ t ∈ Icc 0 l, x + t ∈ X i)
    {Y : Set Point} (my : MeasurableSet Y)
    (cover : ∀ i ∈ I, ∀ y, leafX F G (a i) y ∈ X i →
      ∀ t ∈ uIoc (leafTime F G (a i) y) (leafTime F G (b i) y), (F.sectionPath y t).swap ∈ Y) :
    (∑ i ∈ I, ∫⁻ x in A i, meanTurn (physicalTurns F G g (a i) (b i)) μ x) ≤
      ENNReal.ofReal l * (phaseVariation g Y +
        (∑ i ∈ I, ∫⁻ x in X i, endExcess F G g (a i) (b i) B x) +
          ENNReal.ofReal (2 * B) * ∑ i ∈ I, volume (A i)) := by
  apply (Finset.sum_le_sum (fun i hi =>
    turn_window h hg nb μ support (ma i hi) (mx i hi) (padded i hi) (a i) (b i))).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  exact mul_le_mul_right (add_le_add (add_le_add
    (physical_inner_area h hg ord mx my cover) le_rfl) le_rfl) _

end SquarePacking.WastedSpace.SharpWaste.Gap
