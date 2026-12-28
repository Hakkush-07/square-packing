module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockOrigin
public import SquarePacking.WastedSpace.SharpWaste.Gap.ResetGroups
public import SquarePacking.WastedSpace.SharpWaste.Gap.History
import Mathlib.Tactic.Linarith

/-! # Running unions in the original blocks after sorting and removing gaps -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

namespace NodeChain

variable {n N : ℕ} {X : Finset ℕ} (C : NodeChain (stepNodes n N X))

variable {i j k : ℕ}

theorem group_self (hi : i ∈ C.steps (stepStarts n N X)) : i ∈ C.group i :=
  Finset.mem_filter.mpr ⟨hi,rfl⟩

theorem group_eq (hj : j ∈ C.group i) : C.group j = C.group i := by
  unfold group
  rw [(Finset.mem_filter.mp hj).2]

theorem origin_eq (hj : j ∈ C.group i) : C.origin j = C.origin i := by
  unfold origin
  rw [(Finset.mem_filter.mp hj).2]

theorem group_between (hi : i ∈ C.steps (stepStarts n N X))
    (hj : j ∈ C.group i) (lo : j ≤ k) (up : k ≤ i) : k ∈ C.group i := by
  have eq : C.node k / N = C.node i / N := le_antisymm (Nat.div_le_div_right (C.mono up))
    ((Finset.mem_filter.mp hj).2.symm.trans_le (Nat.div_le_div_right (C.mono lo)))
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (up.trans_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)),?_⟩,eq⟩
  obtain ⟨b,hb,off,l,hl,he⟩ := mem_starts.mp (Finset.mem_filter.mp hi).2
  have pn := lt_of_le_of_lt (Nat.zero_le l) hl
  have quot : C.node k / N = b := by
    rw [eq,← he,Nat.mul_comm b,Nat.mul_add_div pn,Nat.div_eq_of_lt hl,Nat.add_zero]
  refine mem_starts.mpr ⟨b,hb,off,C.node k % N,Nat.mod_lt _ pn,?_⟩
  rw [← quot,Nat.mul_comm,add_comm,Nat.mod_add_div]

def running (U : ℕ → Set ℝ) (i : ℕ) := ⋃ j ∈ C.group i, ⋃ _ : j ≤ i, U j

theorem contains (U : ℕ → Set ℝ) (hi : i ∈ C.steps (stepStarts n N X)) :
    U i ⊆ C.running U i :=
  fun _ h => mem_iUnion₂.mpr ⟨i,C.group_self hi,mem_iUnion.mpr ⟨le_rfl,h⟩⟩

theorem running_mono (U : ℕ → Set ℝ) (hj : j ∈ C.group i) (hj' : j ≤ i) :
    C.running U j ⊆ C.running U i := by
  unfold running
  rw [C.group_eq hj]
  intro x hx
  obtain ⟨k,hk,m⟩ := mem_iUnion₂.mp hx
  obtain ⟨kj,hit⟩ := mem_iUnion.mp m
  exact mem_iUnion₂.mpr ⟨k,hk,mem_iUnion.mpr ⟨kj.trans hj',hit⟩⟩

theorem running_loss (U : ℕ → Set ℝ) (hi : i ∈ C.steps (stepStarts n N X)) :
    C.running U i \ U i ⊆ ⋃ j ∈ C.group i, deletions U j := by
  rintro x ⟨m,miss⟩
  by_contra out
  obtain ⟨j,hj,m⟩ := mem_iUnion₂.mp m
  obtain ⟨ji,hit⟩ := mem_iUnion.mp m
  have keep (k) (jk : j ≤ k) (ki : k ≤ i) : x ∈ U k := by
    induction k,jk using Nat.le_induction with
    | base => exact hit
    | succ k jk ih =>
      have le := Nat.le_of_succ_le ki
      by_contra lost
      exact out (mem_iUnion₂.mpr ⟨k,C.group_between hi hj jk le,ih le,lost⟩)
  exact miss (keep i ji le_rfl)

end NodeChain

end SquarePacking.WastedSpace.SharpWaste.Gap
