module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceCuts
import Mathlib.Tactic.Linarith

/-! # Nonoverlapping flights on a trajectory -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans
open scoped Interval

/-- Intervals may touch, have different lengths or be traversed in reverse. -/
def SeparatedSteps (I : Finset ℕ) (a b : ℕ → ℝ) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    max (a i) (b i) ≤ min (a j) (b j) ∨ max (a j) (b j) ≤ min (a i) (b i)

variable {I : Finset ℕ} {a b : ℕ → ℝ}

theorem separated_chain {t : ℕ → ℝ} (ht : Monotone t ∨ Antitone t) (I : Finset ℕ) :
    SeparatedSteps I t (fun i => t (i+1)) := by
  intro i _ j _ ij
  rcases ht with m | m
  · simp only [max_eq_right (m (Nat.le_succ _)),min_eq_left (m (Nat.le_succ _))]
    exact (lt_or_gt_of_ne ij).imp (fun h => m (Nat.succ_le_of_lt h))
      (fun h => m (Nat.succ_le_of_lt h))
  simp only [max_eq_left (m (Nat.le_succ _)),min_eq_right (m (Nat.le_succ _))]
  exact (lt_or_gt_of_ne ij).symm.imp (fun h => m (Nat.succ_le_of_lt h))
    (fun h => m (Nat.succ_le_of_lt h))

theorem SeparatedSteps.incoming (s : SeparatedSteps I a b) (ν : Measure ℝ)
    (f : ℝ → ℝ≥0∞) :
    (∑ i ∈ I, ∫⁻ t in uIoc (a i) (b i), f t ∂ν) ≤ ∫⁻ t, f t ∂ν := by
  have dis : Set.PairwiseDisjoint (↑I) (fun i => uIoc (a i) (b i)) := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    intro t (ht : t ∈ Ioc (min (a i) (b i)) (max (a i) (b i)))
      (hu : t ∈ Ioc (min (a j) (b j)) (max (a j) (b j)))
    rcases s i hi j hj ne with h|h
    · exact hu.1.not_ge (ht.2.trans h)
    exact ht.1.not_ge (hu.2.trans h)
  rw [← lintegral_biUnion_finset dis (fun _ _ => measurableSet_uIoc)]
  exact setLIntegral_le_lintegral ..

def outgoingInterval (a b : ℝ) := Ico (min a b) (max a b)

theorem SeparatedSteps.outgoing (s : SeparatedSteps I a b) (ν : Measure ℝ)
    (f : ℝ → ℝ≥0∞) :
    (∑ i ∈ I, ∫⁻ t in outgoingInterval (a i) (b i), f t ∂ν) ≤ ∫⁻ t, f t ∂ν := by
  have dis : Set.PairwiseDisjoint (↑I) (fun i => outgoingInterval (a i) (b i)) := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    intro t (ht : t ∈ outgoingInterval (a i) (b i)) (hu : t ∈ outgoingInterval (a j) (b j))
    rcases s i hi j hj ne with h|h
    · exact (ht.2.trans_le h).not_ge hu.1
    exact (hu.2.trans_le h).not_ge ht.1
  rw [← lintegral_biUnion_finset dis (fun _ _ => measurableSet_Ico)]
  exact setLIntegral_le_lintegral ..

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ}

/-- No overlap loss, including when observations hit work endpoints. -/
theorem trace_partition (law : TimeMeasure (Q.value R) R.first R.last ν)
    (s : SeparatedSteps I a b) (c : ℕ → ℝ≥0∞) (f : ℝ → ℝ≥0∞)
    (le : ∀ i ∈ I, ∀ t ∈ uIcc (a i) (b i), c i ≤ f t) :
    (∑ i ∈ I, c i * ENNReal.ofReal |trace Q R (a i) - trace Q R (b i)|) ≤
      ∫⁻ t, f t ∂Q.withEnds R ν := by
  rw [← split_ends,lintegral_add_measure]
  apply le_trans _ (add_le_add (s.incoming _ _) (s.outgoing _ _))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := trace_cuts law (min_le_max : min (a i) (b i) ≤ max (a i) (b i))
  have eq : |trace Q R (min (a i) (b i)) - trace Q R (max (a i) (b i))| =
      |trace Q R (a i) - trace Q R (b i)| := by
    rcases le_total (a i) (b i) with e|e
    · rw [min_eq_left e,max_eq_right e]
    rw [min_eq_right e,max_eq_left e,abs_sub_comm]
  rw [eq] at h
  apply (mul_le_mul_right h (c i)).trans
  rw [mul_add,← setLIntegral_const,← setLIntegral_const]
  exact add_le_add (setLIntegral_mono' measurableSet_Ioc
    (fun t ht => le i hi t ⟨ht.1.le,ht.2⟩)) (setLIntegral_mono' measurableSet_Ico
    (fun t ht => le i hi t ⟨ht.1,ht.2.le⟩))

end SquarePacking.WastedSpace.SharpWaste.Gap
