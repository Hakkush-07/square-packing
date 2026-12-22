module

public import SquarePacking.WastedSpace.TailProfiles.Supports

/-! # Exact limits on rational exponents and on finite lists -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.TailProfiles

open Set Tails Topology

/-- Positive limits exactly at the rational exponents in the interval.
The orientation cap need only tend to infinity. -/
theorem rational {g : ℝ → ℕ} (grow : Tendsto g atTop atTop) :
    ∃ (n : ℝ → ℕ) (P : ∀ L, Packing (Fin (n L)) L L),
      (∀ᶠ L in atTop, (P L).waste ≤ 3900 * L ^ (3 / 5 : ℝ) ∧ (P L).UsesAtMost (g L)) ∧
      ∀ b ∈ Domain, ∃ a : ℝ, 0 ≤ a ∧ (0 < a ↔ ∃ q : ℚ, (q : ℝ) = b) ∧
        Tendsto (fun L => ((P L).tiltTail (L ^ (-b)) : ℝ) /
          L ^ (6 / 5 + 3 * b / 2 : ℝ)) atTop (𝓝 a) := by
  let S := range ((↑) : ℚ → ℝ) ∩ Domain
  have hs : S.Countable := (countable_range ((↑) : ℚ → ℝ)).mono inter_subset_left
  obtain ⟨c, p, bd, supp⟩ := prescribed hs inter_subset_right
  obtain ⟨n, P, ok, lim⟩ := realize p bd (Or.inl grow)
  refine ⟨n, P, ?_, fun b hb => ⟨c b, p.1 b, ?_, ?_⟩⟩
  · filter_upwards [ok, eventually_gt_atTop 0] with L h hl
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right small_factor (cost_pos hl).le), h.2⟩
  · rw [lt_iff_le_and_ne, and_iff_right (p.1 b), ne_comm, ← Function.mem_support, supp]
    exact and_iff_left hb
  · apply (lim b hb).congr'
    filter_upwards [eventually_gt_atTop 0] with L hl
    exact ratio_eq hl (P L) b

private theorem fixed (F : Finset ℝ) :
    Enough (common F) (fun _ => 3 + 2 * F.card) := by
  refine Or.inr ⟨F, ?_, Eventually.of_forall fun _ => le_rfl⟩
  intro b hb
  by_contra h
  exact hb (ite_eq_right (show b ∉ F from h))

/-- The same explicit coefficient at every selected exponent, zero elsewhere. -/
theorem finite_limits {F : Finset ℝ} (hd : ∀ b ∈ F, b ∈ Domain) :
    ∃ (n : ℝ → ℕ) (P : ∀ L, Packing (Fin (n L)) L L),
      (∀ᶠ L in atTop, (P L).waste ≤ 3900 * cost L ∧ (P L).UsesAtMost (3 + 2 * F.card)) ∧
      ∀ b ∈ Domain, Tendsto (fun L => ratio (P L) b) atTop (𝓝 (common F b)) := by
  obtain ⟨p, bd⟩ := common_budget hd
  obtain ⟨n, P, ok, lim⟩ := realize p bd (fixed F)
  refine ⟨n, P, ?_, lim⟩
  filter_upwards [ok, eventually_gt_atTop 0] with L h hl
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right small_factor (cost_pos hl).le), h.2⟩

theorem finite_extra {F : Finset ℝ} (hd : ∀ b ∈ F, b ∈ Domain) {D : ℝ} (big : 2000 ≤ D) :
    ∃ (n : ℕ → ℕ) (P : ∀ k, Packing (Fin (n k)) (extraSide D k) (extraSide D k)),
      (∀ᶠ k in atTop, n k = k ^ 2 + 1 ∧ (P k).UsesAtMost (3 + 2 * F.card)) ∧
      ∀ b ∈ Domain, Tendsto (fun k => ratio (P k) b) atTop (𝓝 (common F b)) := by
  exact extra (common_budget hd).1 (common_budget hd).2 big (fixed F)

end SquarePacking.WastedSpace.TailProfiles
