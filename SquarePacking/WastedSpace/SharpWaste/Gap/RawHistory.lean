module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StepHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Raw occupation error over a whole sample -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {n : ℕ} {L p cut τ : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection} {Q : Set Point} {bit : Point → ℝ}
    {A : Snapshot L cut τ} {a b D : ℝ}

def historyCost (D τ : ℝ) (N : ℕ) (area flux : ℝ≥0∞) :=
  area + ENNReal.ofReal D * (2 * area + flux + N * (4 * ENNReal.ofReal τ))

/-- Sum over ordinary steps only. The total area and flux are each
paid once, irrespective of the number of blocks. -/
theorem raw_history (h : TransversePair F G) (clean : CleanBits P d p Q bit)
    {I : Finset ℕ} {a b : ℕ → ℝ} (ord : SeparatedSteps I a b)
    (U : ℕ → Snapshot L cut τ)
    (read : ∀ i ∈ I, HistoryTrace P d p G (a i) (U i) Q)
    (short : ∀ i ∈ I, ∀ l, leafX F G (a i) l ∈ Icc 0 L →
      |leafTime F G (b i) l - leafTime F G (a i) l| ≤ D) :
    (∑ i ∈ I, ∫⁻ l, stepHistory P d p F G (U i) (a i) (b i) l) ≤
      historyCost D τ I.card (volume Q) (∫⁻ t, lineFlux v t) := by
  have hits := visit_area F h.smooth clean.measurable (I := I)
    (fun i => h.time_measurable (a i)) (fun i => h.time_measurable (b i)) (h.separated ord)
  have le := Finset.sum_le_sum (s := I) fun i hi =>
    step_history h clean (read i hi) (short i hi)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at le
  exact le.trans (add_le_add hits (mul_le_mul_right (add_le_add (add_le_add
    (mul_le_mul_right hits _) (h.leaf_flux_sum ord)) le_rfl) _))

theorem historyCost_mono {N N' : ℕ} {area flux area' flux' : ℝ≥0∞} (count : N ≤ N')
    (ha : area ≤ area') (hf : flux ≤ flux') :
    historyCost D τ N area flux ≤ historyCost D τ N' area' flux' := by
  unfold historyCost
  gcongr

end SquarePacking.WastedSpace.SharpWaste.Gap
