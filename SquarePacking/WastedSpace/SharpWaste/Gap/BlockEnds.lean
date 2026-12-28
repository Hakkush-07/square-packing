module

public import SquarePacking.WastedSpace.SharpWaste.Gap.WholeBlocks
import Mathlib.Tactic.NormNum

/-! # Endpoints retained when grouping the fine steps into blocks -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

namespace NodeChain

variable {n N : ℕ} {X : Finset ℕ} (C : NodeChain (stepNodes n N X))

/-- If the preceding tick is absent, a retained node begins a block.
This includes the first node and the first observation after any gap. -/
theorem begins_block {i : ℕ} (hi : i ≤ C.m)
    (absent : ∀ k, k + 1 = i → k ∉ C.steps (stepStarts n N X)) :
    i ∈ C.wholeStarts := by
  have no {z} (a : z ∈ stepStarts n N X) (eq : z + 1 = C.node i) : False := by
    obtain ⟨k,hk,mem⟩ := C.onto z (start_nodes z a).1
    have live : C.node k ∈ stepStarts n N X := mem.symm ▸ a
    obtain ⟨before,next⟩ := C.next hk (start_nodes _ live).2
    have same : k + 1 = i := C.strict.injOn before hi (next.trans (mem ▸ eq))
    exact absent k same (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr before,live⟩)
  have start : C.node i ∈ stepStarts n N X := by
    apply (Finset.mem_union.mp (C.mem i)).resolve_right
    rintro hit
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hit
    exact no hz eq
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (C.next hi (start_nodes _ start).2).1,start⟩,?_⟩
  obtain ⟨b,hb,ok,j,hj,eq⟩ := mem_starts.mp start
  cases j with
  | zero =>
    have pn : 0 < N := hj
    rw [origin,← eq,add_zero,Nat.mul_comm b,Nat.mul_div_cancel_left _ pn]
  | succ j =>
    exact (no (mem_starts.mpr ⟨b,hb,ok,j,by omega,rfl⟩) eq).elim

theorem after_gap {i : ℕ}
    (hi : i ∈ Finset.range C.m \ C.steps (stepStarts n N X)) :
    i + 1 ∈ C.wholeStarts := by
  obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hi
  exact C.begins_block (Finset.mem_range.mp mem)
    (fun k he => (Nat.succ.inj he).symm ▸ out)

theorem whole_multiple {i : ℕ} (hi : i ∈ C.wholeStarts) : N ∣ C.node i :=
  ⟨C.node i / N,(Finset.mem_filter.mp hi).2.symm⟩

theorem outside_multiple {i : ℕ} (out : C.node i ∉ stepStarts n N X) : N ∣ C.node i := by
  obtain ⟨z,hz,h⟩ := Finset.mem_image.mp ((Finset.mem_union.mp (C.mem i)).resolve_left out)
  obtain ⟨b,hb,ok,j,hj,rfl⟩ := mem_starts.mp hz
  have last : j + 1 = N := by
    by_contra e
    exact out (mem_starts.mpr ⟨b,hb,ok,j+1,by omega,h⟩)
  exact ⟨b + 1,by rw [← h,Nat.add_assoc,last,Nat.mul_comm N,Nat.succ_mul]⟩

theorem whole_ticks {i : ℕ} (hi : i ∈ C.wholeStarts) (j : ℕ) (hj : j ≤ N) :
    C.node (i + j) = C.node i + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step := Finset.mem_filter.mp ((C.whole_block hi).2 j hj).1
    have next := (C.next (Finset.mem_range.mp step.1).le (start_nodes _ step.2).2).2
    rw [← Nat.add_assoc,next,ih (by omega),Nat.add_assoc]

theorem whole_count : C.wholeStarts.card * N ≤ C.m := by
  have count := C.whole_sum_on (S := C.wholeStarts) (T := Finset.range C.m)
    (Finset.Subset.refl _) (fun _ hi j hj =>
      (Finset.mem_filter.mp ((C.whole_block hi).2 j hj).1).1) (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at count
  exact_mod_cast count

end NodeChain

end SquarePacking.WastedSpace.SharpWaste.Gap
