module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MissingBlocks
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-! # Sorting retained observations and compressing maximal gaps -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- A nonempty ordered list with its final value repeated beyond m.
Only the transitions with index less than m belong to the chain. -/
structure NodeChain (S : Finset ℕ) where
  m : ℕ
  node : ℕ → ℕ
  length : S.card = m + 1
  mono : Monotone node
  strict : StrictMonoOn node (Set.Iic m)
  mem : ∀ i, node i ∈ S
  onto : ∀ x ∈ S, ∃ i ≤ m, node i = x

namespace NodeChain

variable {S : Finset ℕ}

def sort (S : Finset ℕ) (ne : S.Nonempty) : NodeChain S :=
  let m := S.card - 1
  have size : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ne)).symm
  let e := S.orderEmbOfFin size
  let k := fun i : ℕ => (⟨min i m,Nat.lt_succ_of_le (min_le_right i m)⟩ : Fin (m + 1))
  { m := m
    node := fun i => e (k i)
    length := size
    mono := fun _ _ h => e.monotone (show min _ m ≤ min _ m from min_le_min h le_rfl)
    strict := by
      intro a ha b hb h
      exact e.strictMono (show min a m < min b m by
        rwa [min_eq_left (show a ≤ m from ha),min_eq_left (show b ≤ m from hb)])
    mem := fun i => S.orderEmbOfFin_mem size (k i)
    onto := by
      intro x hx
      have h : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i,hi⟩ := h
      have le : i.val ≤ m := Nat.le_of_lt_succ i.isLt
      exact ⟨i.val,le,(congrArg e (show k i.val = i from
        Fin.ext (min_eq_left le))).trans hi⟩ }

variable (C : NodeChain S)

theorem next {i : ℕ} (hi : i ≤ C.m) (there : C.node i + 1 ∈ S) :
    i < C.m ∧ C.node (i + 1) = C.node i + 1 := by
  obtain ⟨j,hj,eq⟩ := C.onto _ there
  have ij : i < j := lt_of_not_ge fun h => by
    have := C.mono h
    omega
  have inc := C.strict hi (show i + 1 ≤ C.m from ij.trans_le hj) (Nat.lt_succ_self i)
  have near := C.mono (show i + 1 ≤ j from ij)
  exact ⟨ij.trans_le hj,by omega⟩

def steps (D : Finset ℕ) :=
  (Finset.range C.m).filter (fun i => C.node i ∈ D)

theorem size_steps {D : Finset ℕ} (inside : ∀ x ∈ D, x ∈ S ∧ x + 1 ∈ S) :
    (C.steps D).card = D.card := by
  refine Finset.card_bij (fun i _ => C.node i) (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi j hj eq => C.strict.injOn ?_ ?_ eq) ?_
  · exact (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
  · exact (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).le
  intro x hx
  obtain ⟨mem,succ⟩ := inside x hx
  obtain ⟨i,hi,rfl⟩ := C.onto _ mem
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (C.next hi succ).1,hx⟩,rfl⟩

end NodeChain

end SquarePacking.WastedSpace.SharpWaste.Gap
