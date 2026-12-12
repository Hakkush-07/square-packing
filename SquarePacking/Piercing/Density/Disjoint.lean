module

public import SquarePacking.Piercing.Density.Translation

/-! # Disjoint boxes give a lower bound for closed piercing

Leave positive gaps between the smaller closed boxes so that a boundary mark
cannot count twice. Each box must carry a translated piercing set of its own.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

open HypercubePacking Finset

private theorem box_step {a L : ℝ} {m : ℕ} (hl : (m : ℝ) * a < L) :
    ∃ b : ℝ, a < b ∧ (m : ℝ) * b ≤ L := by
  by_cases hm : m = 0
  · subst m
    exact ⟨a + 1, by linarith, by simpa using hl.le⟩
  have hm' : 0 < (m : ℝ) := by positivity
  exact ⟨L / m, (lt_div_iff₀ hm').mpr (by rwa [mul_comm]),
    (mul_div_cancel₀ L hm'.ne').le⟩

/-- Each of the mᵈ disjoint closed subboxes requires at least
`closedNumber d a` marks of any piercing set in the large container. -/
theorem boxes_le_closedNumber (d : ℕ) {a L : ℝ} {m : ℕ}
    (ha : 0 < a) (hl : (m : ℝ) * a < L) :
    m ^ d * closedNumber d a ≤ closedNumber d L := by
  classical
  obtain ⟨b, hab, hb⟩ := box_step hl
  have hpos := (ha.trans hab).le
  obtain ⟨S, hS, hc⟩ := closedNumber_attained d L
  let corner (u : Fin d → Fin m) : Point d := fun i => (u i).val * b
  let marks (u : Fin d → Fin m) := S.filter fun p => p - corner u ∈ container d a
  have cost (u : Fin d → Fin m) : closedNumber d a ≤ (marks u).card := by
    rw [← Fintype.card_coe]
    apply closedNumber_le_of_cover (fun p : marks u => p.val - corner u)
    intro q hq
    have cont : (q.translate (corner u)).closedTile ⊆ container d L := by
      intro p hp
      have h := hq (UnitCube.mem_translate_closed.mp hp)
      constructor
      · intro i
        have hlo : 0 ≤ p i - corner u i := h.1 i
        exact (mul_nonneg (Nat.cast_nonneg _) hpos).trans (sub_nonneg.mp hlo)
      · intro i
        have hhi : p i - (u i).val * b ≤ a := h.2 i
        have hi : ((u i).val : ℝ) + 1 ≤ m := by exact_mod_cast (u i).isLt
        change p i ≤ L
        linarith only [hhi, hab, hb, mul_le_mul_of_nonneg_right hi hpos]
    obtain ⟨p, hp, hit⟩ := hS _ cont
    have he := UnitCube.mem_translate_closed.mp hit
    exact ⟨⟨p, mem_filter.mpr ⟨hp, hq he⟩⟩, he⟩
  have order {u v : Fin d → Fin m} {p : Point d} (hu : p ∈ marks u) (hv : p ∈ marks v)
      (i : Fin d) : (v i).val ≤ (u i).val := by
    have hlo : 0 ≤ p i - (v i).val * b := (mem_filter.mp hv).2.1 i
    have hhi : p i - (u i).val * b ≤ a := (mem_filter.mp hu).2.2 i
    by_contra! h
    have hi : ((u i).val : ℝ) + 1 ≤ (v i).val := by exact_mod_cast h
    linarith only [hlo, hhi, hab, mul_le_mul_of_nonneg_right hi hpos]
  have apart : (↑(univ : Finset (Fin d → Fin m)) : Set _).PairwiseDisjoint marks := by
    intro u _ v _ huv
    apply disjoint_left.mpr
    intro p hu hv
    exact huv (funext fun i => Fin.ext (le_antisymm (order hv hu i) (order hu hv i)))
  calc
    _ = ∑ _ : Fin d → Fin m, closedNumber d a := by simp
    _ ≤ ∑ u, (marks u).card := sum_le_sum fun u _ => cost u
    _ = (univ.biUnion marks).card := (card_biUnion apart).symm
    _ ≤ S.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
    _ = _ := hc

end SquarePacking.Piercing
