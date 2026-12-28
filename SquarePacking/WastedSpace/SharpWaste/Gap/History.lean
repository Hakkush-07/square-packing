module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Ledger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Running unions, reset runs and the two interval tests
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

variable {α : Type*} (I : ℕ → Set α)

def arrivals (i : ℕ) := I (i+1) \ I i
def deletions (i : ℕ) := I i \ I (i+1)
def visited (n : ℕ) := ⋃ j ≤ n, I j
def changes (D : ℕ → Set α) (n : ℕ) := ⋃ i ∈ Finset.range n, D i

/-- No bound on the intervening widths is required. -/
theorem survives {x : α} {n : ℕ} (out : x ∉ changes (deletions I) n)
    {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) (hit : x ∈ I i) : x ∈ I j := by
  induction j,ij using Nat.le_induction with
  | base => exact hit
  | succ j _ ih =>
    by_contra lost
    exact out (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr jn,ih (by omega),lost⟩)

theorem earlier {x : α} {n : ℕ} (out : x ∉ changes (arrivals I) n)
    {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) (hit : x ∈ I j) : x ∈ I i := by
  induction j,ij using Nat.le_induction with
  | base => exact hit
  | succ j _ ih =>
    apply ih (by omega)
    by_contra missed
    exact out (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr jn,hit,missed⟩)

variable [MeasurableSpace α] (μ : Measure α)

theorem end_gain {i n : ℕ} (h : i ≤ n) :
    μ (I n \ I i) ≤ ∑ j ∈ Finset.range n, μ (arrivals I j) := by
  apply le_trans _ (measure_biUnion_finset_le _ (arrivals I))
  apply measure_mono
  rintro x ⟨hit,out⟩
  by_contra no
  exact out (earlier I no h le_rfl hit)

/-- Replacing a history by its running union costs at most the total
deletions, even if the deletion set is highly fragmented. -/
theorem excess_union (n : ℕ) :
    μ (visited I n \ I n) ≤ ∑ j ∈ Finset.range n, μ (deletions I j) := by
  apply le_trans _ (measure_biUnion_finset_le _ (deletions I))
  apply measure_mono
  rintro x ⟨v,out⟩
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp v
  by_contra no
  exact out (survives I no hi le_rfl hit)

omit [MeasurableSpace α] in
/-- Outside the final-minus-initial set, every change in a run
requires a deletion. This also covers runs with no steps. -/
theorem run_constant {n : ℕ} {x : α} (out : x ∉ changes (deletions I) n)
    (old : x ∉ I n \ I 0) (i : ℕ) (hi : i ≤ n) : x ∈ I i ↔ x ∈ I 0 := by
  constructor
  · intro hit
    by_contra no
    exact old ⟨survives I out hi le_rfl hit,no⟩
  exact survives I out (Nat.zero_le _) hi

/-- A centred interval of radius m cannot miss its centre in a second
interval unless the measure loss is at least m. -/
theorem core {m x : ℝ} {A B : Set ℝ} (inside : Icc (x - m) (x + m) ⊆ A)
    (interval : OrdConnected B) (small : volume (A \ B) < ENNReal.ofReal m) : x ∈ B := by
  have pm : 0 < m := ENNReal.ofReal_pos.mp (bot_le.trans_lt small)
  have left : ∃ u ∈ B, u ≤ x := by
    by_contra! h
    have s : Icc (x-m) x ⊆ A \ B := by
      rintro z ⟨l,u⟩
      exact ⟨inside ⟨l,by linarith⟩,fun hz => (h z hz).not_ge u⟩
    have b := (measure_mono s).trans_lt small
    rw [Real.volume_Icc,sub_sub_cancel] at b
    exact (lt_irrefl _ b)
  have right : ∃ v ∈ B, x ≤ v := by
    by_contra! h
    have s : Icc x (x+m) ⊆ A \ B := by
      rintro z ⟨l,u⟩
      exact ⟨inside ⟨by linarith,u⟩,fun hz => (h z hz).not_ge l⟩
    have b := (measure_mono s).trans_lt small
    rw [Real.volume_Icc,add_sub_cancel_left] at b
    exact (lt_irrefl _ b)
  obtain ⟨u,hu,ux⟩ := left
  obtain ⟨v,hv,xv⟩ := right
  exact interval.out hu hv ⟨ux,xv⟩

variable (J : ℕ → Set ℝ)

/-- Backward test, including a block containing a complete withdrawal. -/
theorem backward_core {n : ℕ} {m x : ℝ}
    (inside : Icc (x - m) (x + m) ⊆ J n)
    (intervals : ∀ i ≤ n, OrdConnected (J i))
    (small : (∑ j ∈ Finset.range n, volume (arrivals J j)) < ENNReal.ofReal m) :
    ∀ i ≤ n, x ∈ J i :=
  fun i hi => core inside (intervals i hi) ((end_gain J volume hi).trans_lt small)

/-- Forward test. The same trim works at every node of a growth block. -/
theorem forward_core {n : ℕ} {m x : ℝ}
    (inside : Icc (x - m) (x + m) ⊆ J 0)
    (intervals : ∀ i ≤ n, OrdConnected (J i))
    (small : (∑ j ∈ Finset.range n, volume (deletions J j)) < ENNReal.ofReal m) :
    ∀ i ≤ n, x ∈ J i := by
  intro i hi
  apply core inside (intervals i hi)
  apply lt_of_le_of_lt _ small
  apply le_trans _ (measure_biUnion_finset_le _ (deletions J))
  apply measure_mono
  rintro y ⟨hit,out⟩
  by_contra no
  exact out (survives J no (Nat.zero_le _) hi hit)

end SquarePacking.WastedSpace.SharpWaste.Gap
