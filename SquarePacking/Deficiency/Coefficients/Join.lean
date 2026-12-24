module

public import SquarePacking.Deficiency.Steps.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Adding two compressed squares

The two off-diagonal grids overlap in a corner of side e < 1.
Omit the bottom right tile of the upper grid, even when one input side is one.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Deficiency.Coefficients

open Steps WastedSpace.Staircase

private theorem notch {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Fit {p | p ∈ box m n ∧ (p.1 < (m : ℝ) - 1 ∨ 1 < p.2)} ((m : ℝ) * n - 1) := by
  have a := Fits.grid (A := univ) (mem_univ _) (m - 1) n
  have b := Fits.grid (A := univ) (mem_univ _) 1 (n - 1)
  rw [Nat.cast_sub hm, Nat.cast_one] at a
  rw [Nat.cast_sub hn, Nat.cast_one, one_mul] at b
  have c : Fit {p : Point | (m : ℝ) - 1 < p.1 ∧ p.1 < m ∧ 1 < p.2 ∧ p.2 < n}
      ((n : ℝ) - 1) := by
    apply b.move ((m : ℝ) - 1) 1
    rintro p ⟨x, x', y, y'⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [show (m : ℝ) * n - 1 = (m - 1 : ℝ) * n + (n - 1) by ring]
  apply a.add c
  · rintro p ⟨x, x', y, y'⟩
    exact ⟨⟨x, by linarith, y, y'⟩, .inl x'⟩
  · rintro p ⟨x, x', y, y'⟩
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact ⟨⟨by linarith, x', by linarith, y'⟩, .inr y⟩
  · rintro p ⟨_, x, _⟩ ⟨y, _⟩
    linarith

private theorem shrink {m : ℕ} {d e : ℝ} {n : ℝ} (hd : 0 < d) (he : e ≤ d)
    (f : Fit {p | room m d p} n) : Fit (box (m - e) (m - e)) n :=
  f.mono (by
    rintro p ⟨x, x', y, y'⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩) le_rfl

private theorem cost (k : ℕ) :
    (packingDeficiency k : ℝ) = (k : ℝ) ^ 2 - strictPackingNumber k := by
  rw [packingDeficiency, Nat.cast_sub (strictPackingNumber_le_sq k), Nat.cast_pow]

set_option maxHeartbeats 800000 in
-- Check all pairwise separations and the four wall bounds for each region.
/-- The one lost tile makes D + 1 subadditive on positive integers. -/
theorem join {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    packingDeficiency (m + n) ≤ packingDeficiency m + packingDeficiency n + 1 := by
  obtain ⟨a, ha, f⟩ := strict hm
  obtain ⟨b, hb, g⟩ := strict hn
  let e := min (min a b) (1 / 2)
  have he : 0 < e := lt_min (lt_min ha hb) (by norm_num)
  have small : e ≤ 1 / 2 := min_le_right ..
  let M : ℝ := m
  let N : ℝ := n
  let S := M + N - e
  let A := box (M - e) (M - e)
  let B := {p : Point | M < p.1 ∧ p.1 < S ∧ M < p.2 ∧ p.2 < S}
  let C := {p : Point | 0 < p.1 ∧ p.1 < M ∧ M - e < p.2 ∧ p.2 < S ∧
    (p.1 < M - 1 ∨ M - e + 1 < p.2)}
  let D := {p : Point | M - e < p.1 ∧ p.1 < S ∧ 0 < p.2 ∧ p.2 < M}
  have fa : Fit A (strictPackingNumber m) := shrink ha (min_le_of_left_le (min_le_left ..)) f
  have fb : Fit B (strictPackingNumber n) := by
    have sub : e ≤ b := min_le_of_left_le (min_le_right ..)
    apply (shrink hb sub g).move M M
    rintro p ⟨x, x', y, y'⟩
    dsimp [B, S, M, N]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have fc : Fit C (M * N - 1) := by
    apply (notch hm hn).move 0 (M - e)
    rintro p ⟨⟨x, x', y, y'⟩, h⟩
    dsimp [C, S, M, N]
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    rcases h with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have fd : Fit D (N * M) := by
    apply (Fits.grid (A := univ) (mem_univ _) n m).move (M - e) 0
    rintro p ⟨x, x', y, y'⟩
    dsimp [D, S, M, N]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have ab : Fit (A ∪ B) ((strictPackingNumber m : ℝ) + strictPackingNumber n) := by
    apply fa.add fb subset_union_left subset_union_right
    rintro p ⟨_, x, _⟩ ⟨y, _⟩
    linarith
  have cd : Fit (C ∪ D) (M * N - 1 + N * M) := by
    apply fc.add fd subset_union_left subset_union_right
    rintro p ⟨_, _, _, _, h | h⟩ ⟨x, _, _, y⟩ <;> linarith
  have all : Fit ((A ∪ B) ∪ (C ∪ D))
      (strictPackingNumber m + strictPackingNumber n + (M * N - 1 + N * M)) := by
    apply ab.add cd subset_union_left subset_union_right
    rintro p (⟨_, x, _, y⟩ | ⟨x, _, y, _⟩) (⟨_, u, v, _⟩ | ⟨u, _, _, v⟩) <;> linarith
  have pos : (1 : ℝ) ≤ M := by unfold M; exact_mod_cast hm
  have pos' : (1 : ℝ) ≤ N := by unfold N; exact_mod_cast hn
  have inside : A ∪ B ∪ (C ∪ D) ⊆ box S S := by
    unfold B C D A S
    rintro p ((⟨x, x', y, y'⟩ | ⟨x, x', y, y'⟩) | (⟨x, x', y, y', _⟩ | ⟨x, x', y, y'⟩)) <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have le := Steps.count (k := m + n) (by omega) (half_pos he)
    ((all.mono inside le_rfl).move (e / 2) (e / 2) (by
      rintro p ⟨x, x', y, y'⟩
      rw [Nat.cast_add]
      change _ < M + N - e at x' y'
      change room (M + N) _ _
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩))
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [cost, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_add, cost, cost]
  dsimp [M, N] at le
  linarith

end SquarePacking.Deficiency.Coefficients
