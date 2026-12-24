module

public import SquarePacking.Deficiency.Steps.Border
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reusable border and the two-board join

In local coordinates the outside square runs from 1 - l to k + 1 - e.
For l = 1 the second board and left grid disappear, leaving a new notch.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Deficiency.Steps

open WastedSpace.Staircase

set_option maxHeartbeats 1200000 in
-- The five regions require all ten pairwise separations and four wall bounds each.
private theorem assemble {k l : ℕ} {d e n m : ℝ} (hk : 2 ≤ k) (hl : 1 ≤ l)
    (small : 8 * d < 1) (he : 0 < e) (ed : e < d)
    (col : Fit {p | wall k d e p} k)
    (first : Fit {p | room k (4 * d) p ∧ free p} n)
    (second : Fit {p | room l (4 * d) p ∧ 1 < l} m) :
    Fit {p | room (k + l : ℕ) (e / 4) p ∧ (l = 1 → free p)} (n + m + 2 * k * l) := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have g : (1 : ℝ) ≤ l := by exact_mod_cast hl
  let K : ℝ := k
  let L : ℝ := l
  change 2 ≤ K at h
  change 1 ≤ L at g
  let A := {p : Point | 1 + 2 * d < p.1 ∧ p.1 < K + 1 - e ∧ 1 < p.2 ∧ p.2 < K + 1 - e ∧
    (3 / 2 + d ≤ p.1 ∨ p.2 ≤ K - e)}
  let B := {p : Point | 1 - L < p.1 ∧ p.1 < 1 - 4 * d ∧ 1 - L < p.2 ∧ p.2 < 1 - 4 * d ∧ 1 < l}
  let C := {p : Point | 1 - e < p.1 ∧ p.1 < K + 1 - e ∧ 1 - L < p.2 ∧ p.2 < 1}
  let D := {p : Point | 1 - L < p.1 ∧ p.1 < 0 ∧ 1 - e < p.2 ∧ p.2 < K + 1 - e}
  let E := {p | wall K d e p}
  have fa : Fit A n := by
    have r : Fit ((fun p : Point => (p.1, K - p.2)) '' {p | room K (4 * d) p ∧ free p}) n :=
      reflectY first K fun _ z => mem_image_of_mem _ z
    apply r.move (1 + 2 * d) (1 - e)
    rintro _ ⟨p, ⟨⟨x, x', y, y'⟩, f⟩, rfl⟩
    dsimp [A]
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    rcases f with i|i
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have fb : Fit B m := by
    apply second.move (1 - L) (1 - L)
    rintro p ⟨⟨x, x', y, y'⟩, ne⟩
    change p.1 < L - 4 * d at x'
    change p.2 < L - 4 * d at y'
    dsimp [B]
    exact ⟨by linarith, by linarith, by linarith, by linarith, ne⟩
  have fc : Fit C (K * L) := by
    have grid : Fit (box K L) (K * L) := Fits.grid (mem_univ _) k l
    apply grid.move (1 - e) (1 - L)
    rintro p ⟨x, x', y, y'⟩
    dsimp [C]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have fd : Fit D ((L - 1) * K) := by
    have grid : Fit (box (L - 1) K) ((L - 1) * K) := by
      have grid := Fits.grid (A := univ) (mem_univ _) (l - 1) k
      rw [Nat.cast_sub hl, Nat.cast_one] at grid
      exact grid
    apply grid.move (1 - L) (1 - e)
    rintro p ⟨x, x', y, y'⟩
    dsimp [D]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have ab : Fit (A ∪ B) (n + m) := by
    apply fa.add fb subset_union_left subset_union_right
    rintro _ ⟨x, _⟩ ⟨_, y, _⟩
    linarith
  have cd : Fit (C ∪ D) (K * L + (L - 1) * K) := by
    apply fc.add fd subset_union_left subset_union_right
    rintro _ ⟨x, _⟩ ⟨_, y, _⟩
    linarith
  have abcd : Fit ((A ∪ B) ∪ (C ∪ D)) (n + m + (K * L + (L - 1) * K)) := by
    apply ab.add cd subset_union_left subset_union_right
    rintro _ (⟨x, _, y, _⟩|⟨_, x, _, y, _⟩) (⟨u, _, _, v⟩|⟨_, u, v, _⟩) <;> linarith
  have all : Fit (((A ∪ B) ∪ (C ∪ D)) ∪ E) (n + m + (K * L + (L - 1) * K) + K) := by
    apply abcd.add (show Fit E K from col) subset_union_left subset_union_right
    rintro p ((⟨x, _, _, _, i⟩|⟨_, _, _, y, _⟩)|(⟨u, _, _, v⟩|⟨_, u, _⟩))
      ⟨w, w', z, _, f, _, j⟩
    · rcases i with i|i <;> rcases j with j|j <;> linarith
    · linarith
    · linarith [f u.le]
    · linarith
  have size : ((k + l : ℕ) : ℝ) = K + L := Nat.cast_add k l
  rw [size]
  have amount : n + m + 2 * K * L = n + m + (K * L + (L - 1) * K) + K := by ring
  change Fit _ (n + m + 2 * K * L)
  rw [amount]
  apply all.move (L - 1 + e / 2) (L - 1 + e / 2)
  intro p hp
  have base : l = 1 → L = 1 := fun h1 => by unfold L; simp [h1]
  have bounds : 1 - L < p.1 ∧ p.1 < K + 1 - e ∧ 1 - L < p.2 ∧ p.2 < K + 1 - e ∧
      (l = 1 → free p) := by
    rcases hp with ((⟨x, x', y, y', _⟩|⟨x, x', y, y', ne⟩)|(⟨x, x', y, y'⟩|⟨x, x', y, y'⟩)) |
      ⟨x, x', y, y', _, f, _⟩
    · exact ⟨by linarith, x', by linarith, y', fun _ => .inr y.le⟩
    · exact ⟨x, by linarith, y, by linarith, fun h1 => (ne.ne h1.symm).elim⟩
    · exact ⟨by linarith, x', y, by linarith, fun _ => .inl (by linarith)⟩
    · exact ⟨x, by linarith, by linarith, y', fun h1 => by exfalso; linarith [base h1]⟩
    · exact ⟨by linarith, by linarith, by linarith, y', fun _ => f⟩
  obtain ⟨x, x', y, y', f⟩ := bounds
  dsimp [room, free]
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun h1 => ?_⟩
  rcases f h1 with i | i
  · exact .inl (by linarith)
  · exact .inr (by linarith)
private theorem join (test : ChainTest) {k l : ℕ} {n m δ : ℝ}
    (hk : 2 ≤ k) (hl : 1 ≤ l) (first : Notched k n)
    (pos : 0 < δ) (second : Fit {p | room l δ p ∧ 1 < l} m) :
    ∃ a : ℝ, 0 < a ∧ Fit {p | room (k + l : ℕ) a p ∧ (l = 1 → free p)} (n + m + 2 * k * l) := by
  obtain ⟨b, hb, f⟩ := first
  let t := min (min b δ) (1 / 4)
  have ht : 0 < t := lt_min (lt_min hb pos) (by norm_num)
  have low : t ≤ b := (min_le_left ..).trans (min_le_left ..)
  have low' : t ≤ δ := (min_le_left ..).trans (min_le_right ..)
  have small : 8 * (t / 8) < 1 := by linarith [show t ≤ 1 / 4 from min_le_right ..]
  obtain ⟨e, he, ed, col⟩ := column test hk (show 0 < t / 8 by linarith) small
  refine ⟨e / 4, by linarith, assemble hk hl small he ed col ?_ ?_⟩
  · exact f.mono (fun _ h => ⟨h.1.mono (by linarith), h.2⟩) le_rfl
  · exact second.mono (fun _ h => ⟨h.1.mono (by linarith), h.2⟩) le_rfl

theorem border (test : ChainTest) {k : ℕ} {n : ℝ} (hk : 2 ≤ k) (first : Notched k n) :
    Notched (k + 1) (n + 2 * k) := by
  have empty : Fit {p | room 1 1 p ∧ 1 < (1 : ℕ)} 0 := by
    have h : Fit (box 0 0) 0 := by simpa using Fits.grid (A := univ) (mem_univ _) 0 0
    exact h.mono (fun _ z => (z.1.asymm z.2.1).elim) le_rfl
  obtain ⟨a, ha, f⟩ := join test hk (le_refl 1) first zero_lt_one (by simpa using empty)
    (m := 0)
  exact ⟨a, ha, f.mono (fun _ z => ⟨z.1, z.2 rfl⟩) (by simp)⟩

theorem splice (test : ChainTest) {k l : ℕ} {n : ℝ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (first : Notched k n) :
    n + strictPackingNumber l + 2 * k * l ≤ strictPackingNumber (k + l) := by
  obtain ⟨δ, hδ, g⟩ := strict (k := l) (by omega)
  obtain ⟨a, ha, f⟩ := join test hk (show 1 ≤ l by omega) first hδ
    (g.mono (fun _ h => ⟨h, hl⟩) le_rfl)
  exact count (by omega) ha (f.mono (fun _ h => h.1) le_rfl)

end SquarePacking.Deficiency.Steps
