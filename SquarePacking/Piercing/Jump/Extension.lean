module

public import SquarePacking.Piercing.Jump.Corners
public import SquarePacking.Piercing.Numbers
import Mathlib.Tactic.Linarith

/-! # Extending the two outer intervals to a longer grid -/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Jump

open HypercubePacking Finset

variable {B L : ℝ} {k : ℕ}

/-- Each coordinate is in an outer interval or beyond the box. -/
def inGrid (B : ℝ) (p : Point 3) : Prop := ∀ i, outer B (p i)

/-- Insert k disjoint closed unit intervals strictly to the right of B,
sharing the spare length equally among the k + 1 gaps. -/
theorem extra_intervals (hl : B + k < L) :
    ∃ c : Fin k → ℝ, (∀ i t, |t - c i| ≤ 1 / 2 → B < t ∧ t ≤ L) ∧
      ∀ i j t, |t - c i| ≤ 1 / 2 → |t - c j| ≤ 1 / 2 → i = j := by
  let δ := (L - (B + k)) / (k + 1 : ℝ)
  have hp : 0 < δ := div_pos (sub_pos.mpr hl) (by positivity)
  have he : δ * (k + 1 : ℝ) = L - (B + k) := div_mul_cancel₀ _ (by positivity)
  let c (i : Fin k) := B + ((i.val : ℝ) + 1) * (1 + δ) - 1 / 2
  have gap {i j : Fin k} (h : i < j) : c i + 1 < c j := by
    have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    unfold c
    linarith only [hp, mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 1 + δ)]
  refine ⟨c, ?_, ?_⟩
  · intro i t h
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    unfold c at h₁ h₂
    constructor
    · linarith only [hp, h₁, show 0 ≤ (i.val : ℝ) * (1 + δ) by positivity]
    · linarith only [hp, h₂, he, mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1 + δ)]
  · intro i j t hi hj
    obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
    obtain ⟨hj₁, hj₂⟩ := abs_le.mp hj
    rcases lt_trichotomy i j with h | h | h
    · linarith only [gap h, hi₂, hj₁]
    · exact h
    · linarith only [gap h, hj₂, hi₁]

open Classical in
/-- Outside the original box every new grid cube requires its own mark.
The eight old corner cubes are counted by their labels alone. -/
theorem grid_extension (hb : 2 < B) (hl : B + k < L)
    (S : Finset (Point 3)) (h : IsUnavoidable L S) :
    (2 + k) ^ 3 ≤ 8 + (S.filter fun p => p ∉ container 3 B ∧ inGrid B p).card := by
  obtain ⟨c, bound, unique⟩ := extra_intervals hl
  let mid : Bool ⊕ Fin k → ℝ := Sum.elim (edge B) c
  have bounds (j : Bool ⊕ Fin k) (t : ℝ) (ht : |t - mid j| ≤ 1 / 2) :
      (0 ≤ t ∧ t ≤ L) ∧ outer B t := by
    cases j with
    | inl b =>
      obtain ⟨⟨h₁, h₂⟩, ho⟩ := slab_bounds hb (b := b) ht
      exact ⟨⟨h₁, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩, ho⟩
    | inr i =>
      obtain ⟨h₁, h₂⟩ := bound i t ht
      exact ⟨⟨by linarith, h₂⟩, by unfold outer; linarith [le_abs_self (t - B / 2)]⟩
  have separate (i j : Bool ⊕ Fin k) (t : ℝ)
      (hi : |t - mid i| ≤ 1 / 2) (hj : |t - mid j| ≤ 1 / 2) : i = j := by
    rcases i with b | i <;> rcases j with b' | j
    · exact congrArg Sum.inl (slab_unique hb (a := b) (b := b') hi hj)
    · exact ((bound j t hj).1.not_ge (slab_bounds hb (b := b) hi).1.2).elim
    · exact ((bound i t hi).1.not_ge (slab_bounds hb (b := b') hj).1.2).elim
    · exact congrArg Sum.inr (unique i j t hi hj)
  let T := S.filter fun p => p ∉ container 3 B ∧ inGrid B p
  let mark : (Fin 3 → Bool) ⊕ ↥T → Point 3 :=
    Sum.elim (fun b i => edge B (b i)) Subtype.val
  have cover (a : Fin 3 → Bool ⊕ Fin k) :
      ∃ z, ∀ i, |mark z i - mid (a i)| ≤ 1 / 2 := by
    let q : UnitCube 3 := ⟨mid ∘ a, .refl ℝ _⟩
    have coord {p} (hp : p ∈ q.closedTile) (i) : |p i - mid (a i)| ≤ 1 / 2 :=
      UnitCube.mem_closedTile.mp hp i
    obtain ⟨p, hp, hq⟩ := h q (by
      intro p hp
      have h' (i) := (bounds (a i) _ (coord hp i)).1
      exact ⟨fun i => (h' i).1, fun i => (h' i).2⟩)
    by_cases hB : p ∈ container 3 B
    · have left (i) : ∃ b, a i = Sum.inl b := by
        have hi := coord hq i
        cases e : a i with
        | inl b => exact ⟨b, rfl⟩
        | inr j =>
          rw [e] at hi
          exact ((bound j _ hi).1.not_ge (hB.2 i)).elim
      choose b hb' using left
      refine ⟨.inl b, fun i => ?_⟩
      rw [hb']
      change |edge B (b i) - edge B (b i)| ≤ 1 / 2
      norm_num
    · have ht : p ∈ T := mem_filter.mpr ⟨hp, hB, fun i => (bounds _ _ (coord hq i)).2⟩
      exact ⟨.inr ⟨p, ht⟩, coord hq⟩
  choose z hz using cover
  have inj : Function.Injective z := by
    intro a b he
    exact funext fun i => separate _ _ _ (hz a i) (by rw [he]; exact hz b i)
  simpa [T] using Fintype.card_le_of_injective z inj

end SquarePacking.Piercing.Jump
