module

public import SquarePacking.WastedSpace.TailProfiles.Realize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Countable supports and the common coefficient at q exponents -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.TailProfiles

open Real Set

/-- Any countable subset can be the exact support, even with the budget for one extra tile. -/
theorem prescribed {S : Set ℝ} (hs : S.Countable) (hd : S ⊆ Domain) :
    ∃ c : ℝ → ℝ, Profile c ∧ Budget c (1 / 100) ∧ Function.support c = S := by
  classical
  obtain ⟨f, hp, sum⟩ := hs.exists_pos_forall_sum_le (by norm_num : (0 : ℝ) < 1 / 100)
  let c (b : ℝ) := if b ∈ S then f b ^ 2 else 0
  have eq : Function.support c = S := by
    ext b
    simp [Function.mem_support, c, (hp b).ne']
  refine ⟨c, ⟨fun b => ?_, fun b h => hd (eq ▸ (show b ∈ Function.support c from h))⟩, ?_, eq⟩
  · unfold c
    split <;> positivity
  · intro F
    have point (b : ℝ) : √(c b) = if b ∈ S then f b else 0 := by
      unfold c
      split
      · exact sqrt_sq (hp b).le
      · exact sqrt_zero
    simp_rw [point, ← Finset.sum_filter]
    exact sum _ fun b hb => (Finset.mem_filter.mp hb).2

/-- The constant profile on a finite set, zero everywhere else. -/
def common (F : Finset ℝ) (b : ℝ) :=
  if b ∈ F then (1 / (100 * F.card : ℝ)) ^ 2 else 0

theorem common_budget {F : Finset ℝ} (hd : ∀ b ∈ F, b ∈ Domain) :
    Profile (common F) ∧ Budget (common F) (1 / 100) := by
  refine ⟨⟨fun b => ?_, fun b hb => hd b (by by_contra h; simp [common, h] at hb)⟩, ?_⟩
  · unfold common
    split <;> positivity
  intro S
  have point (b) : √(common F b) = if b ∈ F then 1 / (100 * F.card : ℝ) else 0 := by
    unfold common
    split
    · exact sqrt_sq (by positivity)
    · exact sqrt_zero
  simp_rw [point, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rcases F.eq_empty_or_nonempty with rfl | ne
  · norm_num
  have cp : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ne
  have le : (↑(S.filter (· ∈ F)).card : ℝ) ≤ F.card :=
    Nat.cast_le.mpr (Finset.card_le_card fun b hb => (Finset.mem_filter.mp hb).2)
  field_simp
  linarith

theorem common_upper {c : ℝ → ℝ} {K a : ℝ} (bd : Budget c K) {F : Finset ℝ}
    (ne : F.Nonempty) (lo : ∀ b ∈ F, a ≤ c b) :
    a ≤ (K / F.card : ℝ) ^ 2 := by
  have cp : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ne
  have h := (Finset.sum_le_sum (fun b hb => sqrt_le_sqrt (lo b hb))).trans (bd F)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h
  exact (sqrt_le_iff.mp ((le_div_iff₀ cp).mpr h)).2

end SquarePacking.WastedSpace.TailProfiles
