module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockEnds
import Mathlib.Tactic.NormNum

/-! # Traversing every retained block and every intervening gap once -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

namespace NodeChain

variable {n N : ℕ} {X : Finset ℕ} (C : NodeChain (stepNodes n N X))

/-- Coarse steps start at the first tick of a retained block or just
before a gap. The last retained node supplies the terminal observation. -/
def coarse := sort (insert C.m (C.wholeStarts ∪
  (Finset.range C.m \ C.steps (stepStarts n N X)))) (Finset.insert_nonempty ..)

theorem boundary {i : ℕ} :
    i ∈ insert C.m (C.wholeStarts ∪ (Finset.range C.m \ C.steps (stepStarts n N X))) ↔
      i ≤ C.m ∧ N ∣ C.node i := by
  constructor
  · intro hi
    rcases Finset.mem_insert.mp hi with h|mem
    · subst i
      exact ⟨le_rfl,C.outside_multiple fun h =>
        (C.next le_rfl (start_nodes _ h).2).1.false⟩
    rcases Finset.mem_union.mp mem with h|h
    · exact ⟨(Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).le,
        C.whole_multiple h⟩
    obtain ⟨lt,out⟩ := Finset.mem_sdiff.mp h
    exact ⟨(Finset.mem_range.mp lt).le,C.outside_multiple fun h =>
      out (Finset.mem_filter.mpr ⟨lt,h⟩)⟩
  rintro ⟨bound,dvd⟩
  rcases bound.eq_or_lt with eq|lt
  · exact Finset.mem_insert.mpr (.inl eq)
  apply Finset.mem_insert.mpr ∘ Or.inr ∘ Finset.mem_union.mpr
  by_cases hit : i ∈ C.steps (stepStarts n N X)
  · exact .inl (Finset.mem_filter.mpr ⟨hit,Nat.mul_div_cancel' dvd⟩)
  exact .inr (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr lt,hit⟩)

theorem coarse_first : C.coarse.node 0 = 0 := by
  have mem := C.boundary.mpr ⟨Nat.zero_le _,C.whole_multiple
    (C.begins_block (Nat.zero_le _) (by intros; omega))⟩
  obtain ⟨k,_,eq⟩ := C.coarse.onto 0 mem
  exact Nat.eq_zero_of_le_zero ((C.coarse.mono (Nat.zero_le k)).trans_eq eq)

theorem coarse_last : C.coarse.node C.coarse.m = C.m := by
  obtain ⟨k,hk,eq⟩ := C.coarse.onto C.m (Finset.mem_insert_self ..)
  exact le_antisymm (C.boundary.mp (C.coarse.mem _)).1 (eq.symm.trans_le (C.coarse.mono hk))

theorem coarse_starts : (Finset.range C.coarse.m).image C.coarse.node =
    C.wholeStarts ∪ (Finset.range C.m \ C.steps (stepStarts n N X)) := by
  ext i
  constructor
  · intro mem
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp mem
    have lt := Finset.mem_range.mp hk
    exact (Finset.mem_insert.mp (C.coarse.mem k)).resolve_left
      (ne_of_lt ((C.coarse.strict lt.le self_mem_Iic lt).trans_eq C.coarse_last))
  intro mem
  obtain ⟨k,hk,eq⟩ := C.coarse.onto i (Finset.mem_insert.mpr (.inr mem))
  have lt : i < C.m := by
    rcases Finset.mem_union.mp mem with h|h
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    exact Finset.mem_range.mp (Finset.mem_sdiff.mp h).1
  refine Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (lt_of_le_of_ne hk ?_),eq⟩
  rintro rfl
  exact lt.ne (eq.symm.trans C.coarse_last)

theorem coarse_step {k : ℕ} (hk : k ∈ Finset.range C.coarse.m) :
    let i := C.coarse.node k
    (i ∈ C.wholeStarts ∧ C.coarse.node (k + 1) = i + N) ∨
      (i ∈ Finset.range C.m \ C.steps (stepStarts n N X) ∧ C.coarse.node (k + 1) = i + 1) := by
  intro i
  have mem : i ∈ C.wholeStarts ∪ (Finset.range C.m \ C.steps (stepStarts n N X)) :=
    C.coarse_starts ▸ Finset.mem_image_of_mem _ hk
  have lt := Finset.mem_range.mp hk
  have inc : i < C.coarse.node (k+1) := C.coarse.strict lt.le lt (Nat.lt_succ_self _)
  rcases Finset.mem_union.mp mem with whole|gap
  · refine .inl ⟨whole,?_⟩
    have bound := (C.whole_block whole).1
    have div := C.whole_multiple whole
    have term := C.boundary.mpr ⟨bound,by
      rw [C.whole_ticks whole N le_rfl]
      exact dvd_add div (dvd_refl _)⟩
    have pn : 0 < N := by
      obtain ⟨_,_,_,j,hj,_⟩ := mem_starts.mp (Finset.mem_filter.mp (Finset.mem_filter.mp whole).1).2
      omega
    obtain ⟨l,_,he⟩ := C.coarse.onto (i+N) term
    have kl : k < l := lt_of_not_ge fun h =>
      (Nat.lt_add_of_pos_right pn).not_ge (he.symm.trans_le (C.coarse.mono h))
    have upper := (C.coarse.mono (show k + 1 ≤ l from kl)).trans_eq he
    have dvdNext := (C.boundary.mp (C.coarse.mem (k+1))).2
    let j := C.coarse.node (k+1) - i
    have eq : C.coarse.node (k+1) = i+j := (Nat.add_sub_of_le inc.le).symm
    rw [eq,C.whole_ticks whole j (by omega)] at dvdNext
    have dj := (Nat.dvd_add_right div).mp dvdNext
    have low := Nat.le_of_dvd (show 0 < j by omega) dj
    omega
  exact .inr ⟨gap,(C.coarse.next lt.le
    (Finset.mem_insert.mpr (.inr (Finset.mem_union_left _ (C.after_gap gap))))).2⟩

theorem coarse_size : C.coarse.m * N ≤ 2 * C.m := by
  let gaps := Finset.range C.m \ C.steps (stepStarts n N X)
  have bound : gaps.card ≤ C.wholeStarts.card := Finset.card_le_card_of_injOn (· + 1)
    (fun _ hi => C.after_gap hi) (fun _ _ _ _ eq => Nat.succ.inj eq)
  have inj : InjOn C.coarse.node (↑(Finset.range C.coarse.m) : Set ℕ) :=
    C.coarse.strict.injOn.mono fun _ hi => (Finset.mem_range.mp hi).le
  have size : C.coarse.m ≤ C.wholeStarts.card + gaps.card := by
    have le := (Finset.card_le_card C.coarse_starts.subset).trans (Finset.card_union_le ..)
    rwa [Finset.card_image_of_injOn inj,Finset.card_range] at le
  have cmp := Nat.mul_le_mul_right N (show C.coarse.m ≤ 2 * C.wholeStarts.card by omega)
  rw [Nat.mul_assoc] at cmp
  exact cmp.trans (Nat.mul_le_mul_left 2 C.whole_count)

/-- The same indexing works for losses, clipped payments and drift.
The first argument of f is the fine index at the start of the transition. -/
theorem coarse_sum {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range C.coarse.m, f (C.coarse.node k) (C.coarse.node (k+1))) =
      (∑ i ∈ C.wholeStarts, f i (i+N)) +
      (∑ i ∈ Finset.range C.m \ C.steps (stepStarts n N X), f i (i+1)) := by
  classical
  let cost := fun i => if i ∈ C.wholeStarts then f i (i+N) else f i (i+1)
  have dis : Disjoint C.wholeStarts (Finset.range C.m \ C.steps (stepStarts n N X)) :=
    Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp b).2 (Finset.mem_filter.mp a).1
  have inj : InjOn C.coarse.node (↑(Finset.range C.coarse.m) : Set ℕ) :=
    C.coarse.strict.injOn.mono fun _ hi => (Finset.mem_range.mp hi).le
  calc
    _ = ∑ i ∈ (Finset.range C.coarse.m).image C.coarse.node, cost i := by
      rw [Finset.sum_image inj]
      apply Finset.sum_congr rfl
      intro k hk
      rcases C.coarse_step hk with ⟨whole,next⟩|⟨gap,next⟩
      · rw [next,show cost _ = _ from ite_eq_left whole]
      rw [next,show cost _ = _ from ite_eq_right (Finset.disjoint_right.mp dis gap)]
    _ = _ := by
      rw [C.coarse_starts,Finset.sum_union dis]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ hi => ite_eq_left hi)
        (Finset.sum_congr rfl fun _ hi => ite_eq_right (Finset.disjoint_right.mp dis hi))

/-- Every interior observation except a first observation after a
gap has a complete block immediately before it. -/
theorem preceded {i : ℕ} (nz : i ≠ 0)
    (mem : i ∈ C.wholeStarts ∪ (Finset.range C.m \ C.steps (stepStarts n N X)))
    (clear : ∀ u ∈ Finset.range C.m \ C.steps (stepStarts n N X), u + 1 ≠ i) :
    ∃ u ∈ C.wholeStarts, u + N = i := by
  rw [← C.coarse_starts] at mem
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp mem
  cases k with
  | zero => exact (nz (eq.symm.trans C.coarse_first)).elim
  | succ k =>
    have prev : k ∈ Finset.range C.coarse.m :=
      Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp hk))
    rcases C.coarse_step prev with ⟨whole,last⟩|⟨gap,last⟩
    · exact ⟨_,whole,last.symm.trans eq⟩
    exact (clear _ gap (last.symm.trans eq)).elim

end NodeChain

end SquarePacking.WastedSpace.SharpWaste.Gap
