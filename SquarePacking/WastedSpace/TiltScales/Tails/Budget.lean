module

public import SquarePacking.WastedSpace.TiltScales.Tails.Basic
import Mathlib.Tactic.Linarith

/-! # The unique extremal list of thresholds -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.Tails

open Finset

/-- First n terms of 2/5, 1/5, 1/10, ... -/
def chain : ℕ → Finset ℝ
  | 0 => ∅
  | n + 1 => insert (2 / 5 : ℝ) ((chain n).image (· / 2))

private theorem inject : Function.Injective (fun x : ℝ => x / 2) := by
  intro x y h
  dsimp at h
  linarith

private theorem fresh {B : Finset ℝ} (h : Valid B) :
    (2 / 5 : ℝ) ∉ B.image (· / 2) := by
  intro hx
  obtain ⟨a,ha,e⟩ := mem_image.mp hx
  linarith [(h a ha).2]

theorem chain_valid (n : ℕ) : Valid (chain n) := by
  induction n with
  | zero => simp [Valid, chain]
  | succ n ih =>
    intro b hb
    rw [chain] at hb
    rcases mem_insert.mp hb with rfl | h
    · exact ⟨by norm_num, le_rfl⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := ih a ha
    exact ⟨by linarith, by linarith⟩

theorem chain_card (n : ℕ) : (chain n).card = n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, card_insert_of_notMem (fresh (chain_valid n)), card_image_of_injective _ inject, ih]

private theorem nested (n : ℕ) : chain n ⊆ chain (n + 1) := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain.eq_2 (n+1), chain.eq_2 n]
    exact insert_subset_insert _ (image_subset_image ih)

theorem chain_budget (n : ℕ) : budget (chain (n + 1)) = n + 3 := by
  have top : (2 / 5 : ℝ) ∈ chain (n+1) := by rw [chain]; exact mem_insert_self ..
  have e : levels (chain (n+1)) = chain (n+2) := by
    rw [levels, sources, insert_eq_of_mem top, chain.eq_2 (n+1)]
    refine Subset.antisymm (union_subset ?_ (subset_insert ..)) ?_
    · simpa only [chain.eq_2 (n+1)] using nested (n+1)
    · exact insert_subset (mem_union_left _ top) subset_union_right
  rw [budget, e, chain_card]

/-- A set and its halves have at least one more element than the set.
Equality forces the recursion defining chain. -/
private theorem rigid {A : Finset ℝ} (h : Valid A)
    (e : (A ∪ A.image (· / 2)).card ≤ A.card + 1)
    (top : (2 / 5 : ℝ) ∈ A) : A = chain A.card := by
  induction A using Finset.induction_on_min with
  | empty => simp [chain]
  | insert a S less ih =>
    have no : a ∉ S := fun ha => (less _ ha).false
    have va := (h a (mem_insert_self ..)).1
    have hs : Valid S := fun _ hb => h _ (mem_insert_of_mem hb)
    have sub : S.image (· / 2) ⊆ insert a S := by
      let T := insert a S ∪ (insert a S).image (· / 2)
      have miss : a / 2 ∉ insert a S := by
        intro hm
        rcases mem_insert.mp hm with he | he
        · linarith
        linarith [less _ he]
      have eq : insert (a / 2) (insert a S) = T := by
        refine Finset.eq_of_subset_of_card_le (insert_subset ?_ subset_union_left) ?_
        · exact mem_union_right _ (mem_image_of_mem _ (mem_insert_self ..))
        rw [card_insert_of_notMem miss]
        exact e
      intro x hx
      have hx' : x ∈ T := mem_union_right _ (image_subset_image (subset_insert a S) hx)
      rw [← eq] at hx'
      rcases mem_insert.mp hx' with rfl | hx'
      · obtain ⟨b,hb,eq⟩ := mem_image.mp hx
        exact False.elim (no (inject eq ▸ hb))
      exact hx'
    have step : insert a S = insert (2 / 5 : ℝ) (S.image (· / 2)) := by
      symm
      refine Finset.eq_of_subset_of_card_le (insert_subset top sub) ?_
      rw [card_insert_of_notMem no, card_insert_of_notMem (fresh hs),
        card_image_of_injective _ inject]
    have ihs : S = chain S.card := by
      rcases S.eq_empty_or_nonempty with hem | hn
      · simp [hem, chain]
      apply ih hs
      · have j := card_le_card (union_subset (subset_insert a S) sub)
        rwa [card_insert_of_notMem no] at j
      rcases mem_insert.mp top with he | hm
      · obtain ⟨b,hb⟩ := hn
        linarith [less b hb, (hs b hb).2]
      exact hm
    rw [card_insert_of_notMem no, chain, ← ihs]
    exact step

theorem minimum {B : Finset ℝ} (h : Valid B) :
    B.card + 2 ≤ budget B ∧ (budget B = B.card + 2 → B = chain B.card) := by
  have hs : Valid (sources B) := fun _ hb => h.source hb
  have top : (2 / 5 : ℝ) ∈ sources B := mem_insert_self ..
  have sub : insert (2 / 5 : ℝ) ((sources B).image (· / 2)) ⊆ levels B :=
    insert_subset (mem_union_left _ top) subset_union_right
  have lb := card_le_card sub
  rw [card_insert_of_notMem (fresh hs), card_image_of_injective _ inject] at lb
  have hB : B ⊆ sources B := subset_insert ..
  have le := card_le_card hB
  unfold budget
  refine ⟨by omega, fun he => ?_⟩
  have eq := Finset.eq_of_subset_of_card_le hB (by omega)
  have w : (levels B).card ≤ (sources B).card + 1 := by omega
  rw [eq]
  exact rigid hs w top

end SquarePacking.WastedSpace.Tails
