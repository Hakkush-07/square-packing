module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OrderedNodes
import Mathlib.Tactic.Linarith

/-! # Counting real steps and merged gaps on a block grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- Starts of ordinary fine steps. -/
def stepStarts (n N : ℕ) (X : Finset ℕ) :=
  (((Finset.range n \ X) ×ˢ Finset.range N).image fun p => p.1 * N + p.2)

/-- The endpoints of all ordinary steps, identified at common leaves. -/
def stepNodes (n N : ℕ) (X : Finset ℕ) :=
  stepStarts n N X ∪ (stepStarts n N X).image (· + 1)

variable {n N i : ℕ} {X : Finset ℕ}

theorem mem_starts :
    i ∈ stepStarts n N X ↔ ∃ b < n, b ∉ X ∧ ∃ j < N, b * N + j = i := by
  simp only [stepStarts,Finset.mem_image,Finset.mem_product,Finset.mem_sdiff,Finset.mem_range]
  constructor
  · rintro ⟨⟨b,j⟩,⟨⟨hb,no⟩,hj⟩,rfl⟩
    exact ⟨b,hb,no,j,hj,rfl⟩
  rintro ⟨b,hb,no,j,hj,rfl⟩
  exact ⟨(b,j),⟨⟨hb,no⟩,hj⟩,rfl⟩

theorem start_nodes (i : ℕ) (hi : i ∈ stepStarts n N X) :
    i ∈ stepNodes n N X ∧ i + 1 ∈ stepNodes n N X :=
  ⟨Finset.mem_union_left _ hi,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hi,rfl⟩)⟩

theorem starts_card (sub : X ⊆ Finset.range n) :
    (stepStarts n N X).card = (n - X.card) * N := by
  have uniq {a b i j : ℕ} (hi : i < N) (hj : j < N) (e : a * N + i = b * N + j) : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · have le := Nat.mul_le_mul_right N h
      rw [Nat.succ_mul] at le
      omega
    · exact h
    have le := Nat.mul_le_mul_right N h
    rw [Nat.succ_mul] at le
    omega
  rw [stepStarts,Finset.card_image_of_injOn,Finset.card_product,Finset.card_sdiff_of_subset sub,
    Finset.card_range,Finset.card_range]
  rintro ⟨a,i⟩ hi ⟨b,j⟩ hj eq
  have ab := uniq (Finset.mem_range.mp (Finset.mem_product.mp hi).2)
    (Finset.mem_range.mp (Finset.mem_product.mp hj).2) eq
  change a * N + i = b * N + j at eq
  change a = b at ab
  exact Prod.ext ab (show i = j by subst b; omega)

theorem nodes_nonempty (sub : X ⊆ Finset.range n) (left : X.card < n) (pn : 0 < N) :
    (stepNodes n N X).Nonempty := by
  have pos : 0 < (stepStarts n N X).card := by
    rw [starts_card sub]
    exact Nat.mul_pos (Nat.sub_pos_of_lt left) pn
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  exact ⟨i,(start_nodes i hi).1⟩

theorem node_range (hi : i ∈ stepNodes n N X) : i ≤ n * N := by
  have le (t) (ht : t ∈ stepStarts n N X) : t < n * N := by
    obtain ⟨b,hb,_,j,hj,rfl⟩ := mem_starts.mp ht
    have h := Nat.mul_le_mul_right N hb
    rw [Nat.succ_mul] at h
    omega
  rcases Finset.mem_union.mp hi with a|a
  · exact (le _ a).le
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp a
  exact le _ hj

namespace NodeChain

variable (C : NodeChain (stepNodes n N X))

theorem blocks (sub : X ⊆ Finset.range n) :
    (C.steps (stepStarts n N X)).card = (n - X.card) * N :=
  (C.size_steps start_nodes).trans (starts_card sub)

/-- An untimed transition begins at the first node of a missing block.
Sorting endpoints prevents multiple charges for one maximal gap. -/
theorem gaps :
    (Finset.range C.m \ C.steps (stepStarts n N X)).card ≤ X.card := by
  let H := Finset.range C.m \ C.steps (stepStarts n N X)
  have sub : H.image C.node ⊆ X.image (· * N) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ix,out⟩ := Finset.mem_sdiff.mp hi
    have il := Finset.mem_range.mp ix
    have no : C.node i ∉ stepStarts n N X :=
      fun h => out (Finset.mem_filter.mpr ⟨ix,h⟩)
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp ((Finset.mem_union.mp (C.mem i)).resolve_left no)
    obtain ⟨b,hb,off,j,hj,rfl⟩ := mem_starts.mp hu
    have last : j + 1 = N := by
      by_contra h
      exact no (mem_starts.mpr ⟨b,hb,off,j + 1,by omega,by omega⟩)
    have e : (b + 1) * N = C.node i := by rw [Nat.succ_mul]; omega
    have before : C.node i < n * N :=
      (C.strict il.le (show i + 1 ≤ C.m from il) (Nat.lt_succ_self i)).trans_le
        (node_range (C.mem _))
    have lt : b + 1 < n := lt_of_not_ge fun h =>
      before.not_ge ((Nat.mul_le_mul_right N h).trans_eq e)
    exact Finset.mem_image.mpr ⟨b + 1,by
      by_contra good
      exact no (mem_starts.mpr ⟨b + 1,lt,good,0,by omega,by omega⟩),e⟩
  have inj : Set.InjOn C.node H := C.strict.injOn.mono fun i hi =>
    (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1).le
  have size := (Finset.card_le_card sub).trans Finset.card_image_le
  rwa [Finset.card_image_of_injOn inj] at size

end NodeChain

end SquarePacking.WastedSpace.SharpWaste.Gap
