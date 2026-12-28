module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GrowthCharges

/-! # Ordinary blocks after compressing the missing portions of the grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap.NodeChain

variable {n N : ℕ} {X : Finset ℕ} (C : NodeChain (stepNodes n N X))

/-- First fine step in each retained block. The indices here belong to the
compressed chain, whereas the divisibility test uses the original grid. -/
def wholeStarts :=
  (C.steps (stepStarts n N X)).filter (fun i => C.origin i = C.node i)

theorem whole_block {i : ℕ} (hi : i ∈ C.wholeStarts) :
    i + N ≤ C.m ∧ ∀ j < N, i + j ∈ C.steps (stepStarts n N X) ∧
      C.origin (i + j) = C.node i ∧ i + j ∈ C.group i := by
  obtain ⟨step,first⟩ := Finset.mem_filter.mp hi
  obtain ⟨lt,start⟩ := Finset.mem_filter.mp step
  obtain ⟨b,hb,ok,k,hk,eq⟩ := mem_starts.mp start
  have pn := lt_of_le_of_lt (Nat.zero_le k) hk
  have div : C.node i / N = b := by
    rw [← eq,Nat.mul_comm b,Nat.mul_add_div pn,Nat.div_eq_of_lt hk,Nat.add_zero]
  have base : C.node i = N * b := by rw [← first,origin,div]
  have hit (j) (hj : j < N) : N * b + j ∈ stepStarts n N X :=
    mem_starts.mpr ⟨b,hb,ok,j,hj,by rw [Nat.mul_comm]⟩
  have tick (j : ℕ) (hj : j ≤ N) : i + j ≤ C.m ∧ C.node (i + j) = N * b + j := by
    induction j with
    | zero => exact ⟨(Finset.mem_range.mp lt).le,base⟩
    | succ j ih =>
      obtain ⟨bound,node⟩ := ih (by omega)
      have mem : C.node (i + j) ∈ stepStarts n N X := node.symm ▸ hit j hj
      obtain ⟨before,next⟩ := C.next bound (start_nodes _ mem).2
      exact ⟨before,by rw [← Nat.add_assoc,next,node,Nat.add_assoc]⟩
  refine ⟨(tick N le_rfl).1,?_⟩
  intro j hj
  have node := (tick j hj.le).2
  have mem : i + j ∈ C.steps (stepStarts n N X) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.add_lt_add_left hj i).trans_le
      (tick N le_rfl).1),node.symm ▸ hit j hj⟩
  have group : i + j ∈ C.group i := Finset.mem_filter.mpr ⟨mem,by
    rw [node,div,Nat.mul_add_div pn,Nat.div_eq_of_lt hj,Nat.add_zero]⟩
  exact ⟨mem,(C.origin_eq group).trans first,group⟩

theorem whole_injective {i j k l : ℕ} (hi : i ∈ C.wholeStarts) (hk : k ∈ C.wholeStarts)
    (hj : j < N) (hl : l < N) (same : i + j = k + l) : i = k := by
  obtain ⟨le,left⟩ := C.whole_block hi
  obtain ⟨le',right⟩ := C.whole_block hk
  apply C.strict.injOn (show i ≤ C.m by omega) (show k ≤ C.m by omega)
  exact (left j hj).2.1.symm.trans ((congrArg C.origin same).trans (right l hl).2.1)

/-- Costs on any collection of complete blocks use each fine step at most once. -/
theorem whole_sum_on {S T : Finset ℕ} (sub : S ⊆ C.wholeStarts)
    (mem : ∀ i ∈ S, ∀ j < N, i + j ∈ T) (f : ℕ → ℝ≥0∞) :
    (∑ i ∈ S, ∑ j ∈ Finset.range N, f (i + j)) ≤
      ∑ k ∈ T, f k := by
  let add := fun p : ℕ × ℕ => p.1 + p.2
  have inj : InjOn add (↑(S ×ˢ Finset.range N) : Set (ℕ × ℕ)) := by
    rintro ⟨i,j⟩ h ⟨k,l⟩ h' same
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    obtain ⟨hk,hl⟩ := Finset.mem_product.mp h'
    have e := C.whole_injective (sub hi) (sub hk) (Finset.mem_range.mp hj)
      (Finset.mem_range.mp hl) same
    change i + j = k + l at same
    exact Prod.ext e (show j = l by omega)
  have inc : (S ×ˢ Finset.range N).image add ⊆ T := by
    intro k hk
    obtain ⟨⟨i,j⟩,h,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    exact mem i hi j (Finset.mem_range.mp hj)
  apply le_trans _ (Finset.sum_le_sum_of_subset (f := f) inc)
  rw [Finset.sum_image inj,Finset.sum_product]

theorem whole_sum {S : Finset ℕ} (sub : S ⊆ C.wholeStarts) (f : ℕ → ℝ≥0∞) :
    (∑ i ∈ S, ∑ j ∈ Finset.range N, f (i + j)) ≤
      ∑ k ∈ C.steps (stepStarts n N X), f k :=
  C.whole_sum_on sub (fun _ hi j hj => ((C.whole_block (sub hi)).2 j hj).1) f

/-- Charge one jump per reset block even when several jumps occur together. -/
theorem whole_resets {S : Finset ℕ} (sub : S ⊆ C.wholeStarts) (J : Finset ℕ) :
    (S \ C.growth J).card ≤ J.card := by
  have pick (i) (hi : i ∈ S \ C.growth J) : ∃ j ∈ J, C.node i = C.origin j := by
    obtain ⟨si,out⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨step,first⟩ := Finset.mem_filter.mp (sub si)
    have mem : i ∈ J.biUnion C.group := by
      by_contra no
      exact out (Finset.mem_sdiff.mpr ⟨step,no⟩)
    obtain ⟨j,hj,inside⟩ := Finset.mem_biUnion.mp mem
    exact ⟨j,hj,first.symm.trans (C.origin_eq inside)⟩
  choose! jump there eq using pick
  refine Finset.card_le_card_of_injOn jump (fun i hi => there i hi) ?_
  intro i hi k hk same
  have before (i) (h : i ∈ S \ C.growth J) : i ≤ C.m :=
    (Nat.le_add_right i N).trans (C.whole_block (sub (Finset.mem_sdiff.mp h).1)).1
  apply C.strict.injOn (before _ hi) (before _ hk)
  exact (eq i hi).trans ((congrArg C.origin same).trans (eq k hk).symm)

end SquarePacking.WastedSpace.SharpWaste.Gap.NodeChain
