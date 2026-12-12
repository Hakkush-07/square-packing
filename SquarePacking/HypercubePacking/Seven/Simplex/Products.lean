module

public import SquarePacking.HypercubePacking.Seven.Simplex.Values
import Mathlib.Data.Finset.Max

/-! # The fifteen smallest pair products

The verifier sorts lower bounds for the 21 unordered pairs. Even when the
marked set uses both orientations or includes a diagonal entry, at least
fifteen different unordered pairs remain.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.Seven

private theorem smallest_sum {α : Type} [DecidableEq α] {A S T : Finset α} {L : α → ℝ}
    (hn : ∀ a ∈ A, 0 ≤ L a) (ht : T ⊆ A) (hne : T.Nonempty)
    (hs : ∀ a ∈ T, ∀ b ∈ A \ T, L a ≤ L b) (hu : S ⊆ A) (hc : T.card ≤ S.card) :
    ∑ a ∈ T, L a ≤ ∑ a ∈ S, L a := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image T L hne
  have hdiff : (T \ S).card ≤ (S \ T).card := by
    have h := card_sdiff_add_card_inter T S
    rw [inter_comm] at h
    have := card_sdiff_add_card_inter S T
    omega
  rw [← sum_inter_add_sum_sdiff T S, ← sum_inter_add_sum_sdiff S T, inter_comm T S]
  apply add_le_add le_rfl
  calc
    _ ≤ (T \ S).card • L x :=
      sum_le_card_nsmul _ _ _ fun a ha => hmax a (mem_sdiff.mp ha).1
    _ ≤ (S \ T).card • L x := nsmul_le_nsmul_left (hn x (ht hx)) hdiff
    _ ≤ _ := card_nsmul_le_sum _ _ _ fun b hb =>
      hs x hx b (mem_sdiff.mpr ⟨hu (mem_sdiff.mp hb).1, (mem_sdiff.mp hb).2⟩)

/-- The sorted lower bounds give a uniform correction for every choice of up to six marks. -/
theorem fifteen_le_remainder {p : Vec} {L : Axis × Axis → ℝ} {T M : Finset (Axis × Axis)}
    (hn : ∀ a ∈ pairs, 0 ≤ L a) (hl : ∀ a ∈ pairs, L a ≤ p a.1 * p a.2)
    (ht : T ⊆ pairs) (hcard : T.card = 15)
    (hs : ∀ a ∈ T, ∀ b ∈ pairs \ T, L a ≤ L b) (hm : M.card ≤ 6) :
    (∑ a ∈ T, L a) ≤ remainder M p := by
  let ordered (a : Axis × Axis) := if a.1 < a.2 then a else a.swap
  let S := pairs.filter fun a => ¬(a ∈ M ∨ a.swap ∈ M)
  have hsub : pairs \ M.image ordered ⊆ S := by
    intro a ha
    obtain ⟨ha, hnot⟩ := mem_sdiff.mp ha
    have hlt := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨ha, fun h => hnot ?_⟩
    rcases h with h | h
    · exact mem_image.mpr ⟨a, h, ite_eq_left hlt⟩
    · exact mem_image.mpr ⟨a.swap, h, by simp [ordered, not_lt.mpr hlt.le]⟩
  have hc : T.card ≤ S.card := by
    have hm' : (M.image ordered).card ≤ 6 := card_image_le.trans hm
    have hp : pairs.card = 21 := by decide +kernel
    exact le_trans (by omega) ((le_card_sdiff _ _).trans (card_le_card hsub))
  have hu : S ⊆ pairs := filter_subset _ _
  calc
    _ ≤ ∑ a ∈ S, L a := smallest_sum hn ht (card_pos.mp (by omega)) hs hu hc
    _ ≤ ∑ a ∈ S, p a.1 * p a.2 := sum_le_sum fun a ha => hl a (hu ha)
    _ = remainder M p := by simp only [S, sum_filter, ite_not, remainder]

end SquarePacking.HypercubePacking.Seven
