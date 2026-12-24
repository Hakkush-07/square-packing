module

public import SquarePacking.Deficiency.Steps.Corner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two strict boards with a unit corner in common -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Deficiency.Steps

open WastedSpace.Staircase

/-- Diagonal overlap. Delete on the board with the larger cut. -/
private theorem overlap_at {k l : ℕ} {d e w v n m : ℝ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hd : 0 < d) (he : 0 < e) (ord : v ≤ w)
    (left : Fit {p | clipped k d w p} (n - 1)) (right : Fit {p | whole l e v p} m) :
    n + m + 2 * ((k : ℝ) - 1) * (l - 1) - 1 ≤ strictPackingNumber (k + l - 1) := by
  let K : ℝ := k
  let L : ℝ := l
  have a : 2 ≤ K := by unfold K; exact_mod_cast hk
  have b : 2 ≤ L := by unfold L; exact_mod_cast hl
  have size : ((k + l - 1 : ℕ) : ℝ) = K + L - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  let t := min (min d e) (1 / 4)
  have ht : 0 < t := lt_min (lt_min hd he) (by norm_num)
  have htd : t ≤ d := (min_le_left ..).trans (min_le_left ..)
  have hte : t ≤ e := (min_le_left ..).trans (min_le_right ..)
  have half : t ≤ 1 / 4 := min_le_right ..
  let A := {p : Point | room K d p ∧
    (K - 1 < p.1 → K - 1 < p.2 → w < K - p.1 ∧ 1 < K - p.1 + (K - p.2))}
  let B := {p : Point | K - 1 + e < p.1 ∧ p.1 < K + L - 1 - e ∧
    K - 1 + e < p.2 ∧ p.2 < K + L - 1 - e ∧
    (p.1 < K → p.2 < K → 1 < (p.1 - (K - 1)) + (p.2 - (K - 1)) ∨ 1 - v < p.1 - (K - 1))}
  have fa : Fit A (n - 1) := by
    apply left.halfTurn K K
    rintro p ⟨⟨x, x', y, y'⟩, g⟩
    change p.1 < K - d at x'
    change p.2 < K - d at y'
    dsimp [A, room]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    intro h i
    obtain ⟨u, z⟩ := g ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
  have fb : Fit B m := by
    have r : Fit (Prod.swap '' {p | whole l e v p}) m :=
      transpose right fun _ h => mem_image_of_mem _ h
    apply r.move (K - 1) (K - 1)
    rintro _ ⟨p, ⟨⟨x, x', y, y'⟩, g⟩, rfl⟩
    change p.1 < L - e at x'
    change p.2 < L - e at y'
    dsimp [B, Prod.swap]
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro i j
    rcases g ⟨by linarith, by linarith⟩ with ⟨_, u⟩ | u
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have pair : Fit (A ∪ B) (n - 1 + m) := by
    apply fa.add fb subset_union_left subset_union_right
    rintro p ⟨⟨_, x, _, y⟩, f⟩ ⟨u, _, z, _, g⟩
    obtain ⟨i, j⟩ := f (by linarith) (by linarith)
    rcases g (by linarith) (by linarith) with h|h <;> linarith
  let C := {p : Point | t / 2 < p.1 ∧ p.1 < K - 1 + t / 2 ∧
    K - t / 2 < p.2 ∧ p.2 < K + L - 1 - t / 2}
  let D := Prod.swap '' C
  have fc : Fit C ((K - 1) * (L - 1)) := by
    have grid : Fit (box (K - 1) (L - 1)) ((K - 1) * (L - 1)) := by
      have h := Fits.grid (A := univ) (mem_univ _) (k - 1) (l - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at h
      exact h
    apply grid.move (t / 2) (K - t / 2)
    rintro z ⟨u, u', v, v'⟩
    dsimp [C]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have fd : Fit D ((K - 1) * (L - 1)) := transpose fc fun _ h => mem_image_of_mem _ h
  have grids : Fit (C ∪ D) ((K - 1) * (L - 1) + (K - 1) * (L - 1)) := by
    apply fc.add fd subset_union_left subset_union_right
    rintro _ c ⟨z, ⟨_, _, y, _⟩, rfl⟩
    have x : z.2 < K - 1 + t / 2 := c.2.1
    linarith
  apply count (k := k + l - 1) (by omega) (show 0 < t / 2 by linarith)
  rw [size]
  refine (pair.add (T := {p | room (K + L - 1) (t / 2) p}) grids ?_ ?_ ?_).lower ?_
  · rintro p (⟨⟨x, u, y, z⟩, _⟩|⟨x, u, y, z, _⟩) <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro p (⟨x, u, y, z⟩|⟨p, ⟨x, u, y, z⟩, rfl⟩) <;>
      simp only [mem_ofPred_eq, room, Prod.swap] <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro p (⟨⟨x, u, y, z⟩, _⟩|⟨x, u, y, z, _⟩) (⟨i, j, r, s⟩|⟨p, ⟨i, j, r, s⟩, rfl⟩) <;>
      (try dsimp [Prod.swap] at *) <;> linarith
  · change n + m + 2 * (K - 1) * (L - 1) - 1 ≤ _
    linarith

theorem overlap (test : CornerTest) {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    packingDeficiency (k + l - 1) ≤ packingDeficiency k + packingDeficiency l := by
  obtain ⟨d, hd, f⟩ := strict (k := k) (by omega)
  obtain ⟨e, he, g⟩ := strict (k := l) (by omega)
  obtain ⟨w, clip, full⟩ := (cut test hd f).1
  obtain ⟨v, clip', full'⟩ := (cut test he g).1
  have fit : (strictPackingNumber k : ℝ) + strictPackingNumber l +
      2 * ((k : ℝ) - 1) * (l - 1) - 1 ≤ strictPackingNumber (k + l - 1) := by
    rcases le_total v w with h|h
    · exact overlap_at hk hl hd he h clip full'
    · have le := overlap_at hl hk he hd h clip' full
      rw [Nat.add_comm l k] at le
      linarith
  have alg : ((k + l - 1 : ℕ) : ℝ) ^ 2 =
      (k : ℝ) ^ 2 + (l : ℝ) ^ 2 + 2 * ((k : ℝ) - 1) * (l - 1) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
  have bound : (k + l - 1) ^ 2 + strictPackingNumber k + strictPackingNumber l ≤
      k ^ 2 + l ^ 2 + strictPackingNumber (k + l - 1) := by
    have real : ((k + l - 1 : ℕ) : ℝ) ^ 2 + strictPackingNumber k + strictPackingNumber l ≤
        (k : ℝ) ^ 2 + (l : ℝ) ^ 2 + strictPackingNumber (k + l - 1) := by linarith
    exact_mod_cast real
  unfold packingDeficiency
  omega

end SquarePacking.Deficiency.Steps
