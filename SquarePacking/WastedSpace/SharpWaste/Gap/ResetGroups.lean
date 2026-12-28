module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PairedSteps
public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanShare
public import SquarePacking.WastedSpace.SharpWaste.Gap.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reset blocks on the compressed chain -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

namespace NodeChain

variable {n N : ℕ} {X : Finset ℕ} (C : NodeChain (stepNodes n N X))

def group (i : ℕ) :=
  (C.steps (stepStarts n N X)).filter (fun j => C.node j / N = C.node i / N)

theorem group_size (pn : 0 < N) (i : ℕ) : (C.group i).card ≤ N := by
  apply Finset.card_le_card_of_injOn (fun j => C.node j % N) (t := Finset.range N) _ _
    |>.trans (Finset.card_range N).le
  · intro j _
    exact Finset.mem_range.mpr (Nat.mod_lt _ pn)
  intro j hj k hk e
  obtain ⟨aj,ej⟩ := Finset.mem_filter.mp hj
  obtain ⟨ak,ek⟩ := Finset.mem_filter.mp hk
  apply C.strict.injOn (Finset.mem_range.mp (Finset.mem_filter.mp aj).1).le
    (Finset.mem_range.mp (Finset.mem_filter.mp ak).1).le
  change C.node j % N = C.node k % N at e
  have h := Nat.mod_add_div (C.node j) N
  rw [e,ej,← ek,Nat.mod_add_div] at h
  exact h.symm

open Classical in
def jumpSet {ε : ℝ} (s : ℕ → Step ε) := (Finset.range C.m).filter (fun i => (s i).reset)

variable {ε T b : ℝ}

/-- Every nonzero integer is marked. A reset block contains all the
ordinary steps of its original block, with no step from a missing strip. -/
theorem group_time (pn : 0 < N) (pe : 0 ≤ ε) (len : N * ε ≤ b)
    (s : ℕ → Step ε) (J : Finset ℕ) :
    (∑ i ∈ J.biUnion C.group, (s i).duration) ≤ b * J.card := by
  have bound : (J.biUnion C.group).card ≤ J.card * N := by
    apply Finset.card_biUnion_le.trans
    simpa only [Finset.sum_const,smul_eq_mul] using
      (Finset.sum_le_sum (s := J) fun i _ => C.group_size pn i)
  have le (i) : (s i).duration ≤ ε := by
    unfold Step.duration
    split
    · exact le_rfl
    exact pe
  apply (Finset.sum_le_sum (fun i _ => le i)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) pe).trans
  rw [Nat.cast_mul,mul_assoc,mul_comm b]
  exact mul_le_mul_of_nonneg_left len (Nat.cast_nonneg _)

def realizes {ε b T : ℝ} (M : Mesh b T ε) (g d : ℕ → ℝ) :=
  M.indices = Finset.range C.m ∧
  (∀ i, (M.step i).gain = g i ∧ (M.step i).drop = d i ∧
    ((M.step i).turn.isSome = true ↔ i ∈ C.steps (stepStarts n N X))) ∧
  M.jumps = C.jumpSet M.step ∧ M.resetBlocks = M.jumps.biUnion C.group

theorem mesh {D g d : ℕ → Bool → ℝ} {cap err H η : ℝ}
    (pn : 0 < N) (pe : 0 ≤ ε) (small : ε ≤ 1 / 2) (ne : 0 ≤ η) (len : N * ε ≤ b)
    (exchange : ChainExchange C.m D g d cap err) (side : Bool)
    (ends : ∀ j, |D C.m j - D 0 j| ≤ H)
    (both : PairedTicks (C.steps (stepStarts n N X)) D side ε η)
    (cover : T - b ^ 3 * T ≤ (C.steps (stepStarts n N X)).card * ε)
    (cost : shareBound cap err H ε η C.m (C.steps (stepStarts n N X)).card ≤ T + b ^ 3 * T)
    (noise : err + C.m * η ≤ b ^ 3 * T) :
    ∃ M : Mesh b T ε, C.realizes M (fun i => g i side) (fun i => d i side) := by
  classical
  have sub : C.steps (stepStarts n N X) ⊆ Finset.range C.m := Finset.filter_subset ..
  have div := exchange.share sub side pe small ne ends both.2
  obtain ⟨s,data,time,errors⟩ := clock_steps (D := fun i => D i side)
    (g := fun i => g i side) (d := fun i => d i side) sub (fun i => exchange.positive i side)
    (fun i => exchange.deleted i side) ne (exchange.signed side) both.1
  let M : Mesh b T ε := {
    indices := Finset.range C.m
    step := s
    jumps := C.jumpSet s
    resetBlocks := (C.jumpSet s).biUnion C.group
    jump_indices := Finset.filter_subset ..
    jumps_nonzero := fun _ hi => (Finset.mem_filter.mp hi).2
    reset_indices := by
      intro i hi
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
      exact sub (Finset.mem_filter.mp hj).1
    reset_time := C.group_time pn pe len s _
    gains := by simp_rw [fun i => (data i).1]; exact div.1.trans cost
    drops := by simp_rw [fun i => (data i).2.1]; exact div.2.1.trans cost
    clock := cover.trans_eq time.symm
    noise := errors.trans noise }
  exact ⟨M,rfl,data,rfl,rfl⟩

end NodeChain

end SquarePacking.WastedSpace.SharpWaste.Gap
