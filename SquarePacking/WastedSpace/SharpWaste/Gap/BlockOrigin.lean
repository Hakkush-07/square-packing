module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockChain
public import SquarePacking.WastedSpace.SharpWaste.Gap.TimeCuts
import Mathlib.Tactic.Linarith

/-! # Changing all sections of a block to its initial leaf -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

namespace NodeChain

variable {n N : ℕ} {X : Finset ℕ} (C : NodeChain (stepNodes n N X))

def origin (i : ℕ) := N * (C.node i / N)

theorem origin_le (i : ℕ) : C.origin i ≤ C.node i := Nat.mul_div_le _ _

theorem origin_start {i : ℕ} (hi : i ∈ C.steps (stepStarts n N X)) :
    C.origin i ∈ stepStarts n N X := by
  obtain ⟨b,hb,g,j,hj,eq⟩ := mem_starts.mp (Finset.mem_filter.mp hi).2
  have p := lt_of_le_of_lt (Nat.zero_le j) hj
  refine mem_starts.mpr ⟨b,hb,g,0,p,?_⟩
  rw [origin,← eq,Nat.mul_comm b,Nat.mul_add_div p,Nat.div_eq_of_lt hj,Nat.add_zero,Nat.add_zero]

private theorem before {i j : ℕ} (hi : i ∈ C.steps (stepStarts n N X))
    (hj : j ∈ C.steps (stepStarts n N X)) (lt : i < j) (eq : C.node i % N = C.node j % N) :
    C.node i ≤ C.origin j := by
  have h := C.strict (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
    (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).le lt
  have pos : 0 < N := by
    obtain ⟨_,_,_,k,hk,_⟩ := mem_starts.mp (Finset.mem_filter.mp hi).2
    exact lt_of_le_of_lt (Nat.zero_le k) hk
  have drop : C.node i / N < C.node j / N := by
    by_contra! le
    have m := Nat.mul_le_mul_left N le
    have a := Nat.mod_add_div (C.node i) N
    have b := Nat.mod_add_div (C.node j) N
    rw [eq] at a
    omega
  have off := Nat.mul_le_mul_left N (Nat.succ_le_of_lt drop)
  rw [Nat.mul_succ] at off
  unfold origin
  have last := Nat.mod_add_div (C.node i) N
  have small := Nat.mod_lt (C.node i) pos
  omega

/-- At a fixed offset within the blocks the paths back to the first
leaf have disjoint interiors. Gaps require no regular spacing. -/
theorem origin_separated {f : ℕ → ℝ} (ord : Monotone f ∨ Antitone f) (k : ℕ) :
    SeparatedSteps ((C.steps (stepStarts n N X)).filter (fun i => C.node i % N = k))
      (f ∘ C.origin) (f ∘ C.node) := by
  intro i hi j hj ne
  obtain ⟨ai,ei⟩ := Finset.mem_filter.mp hi
  obtain ⟨aj,ej⟩ := Finset.mem_filter.mp hj
  have a := C.origin_le i
  have b := C.origin_le j
  rcases ord with m|m
  · simp only [Function.comp_apply,max_eq_right (m a),min_eq_left (m a),
      max_eq_right (m b),min_eq_left (m b)]
    exact (lt_or_gt_of_ne ne).imp (fun lt => m (C.before ai aj lt (ei.trans ej.symm)))
      (fun lt => m (C.before aj ai lt (ej.trans ei.symm)))
  simp only [Function.comp_apply,max_eq_left (m a),min_eq_right (m a),
    max_eq_left (m b),min_eq_right (m b)]
  exact (lt_or_gt_of_ne ne).symm.imp (fun lt => m (C.before aj ai lt (ej.trans ei.symm)))
    (fun lt => m (C.before ai aj lt (ei.trans ej.symm)))

end NodeChain

end SquarePacking.WastedSpace.SharpWaste.Gap
