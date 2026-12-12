module

public import SquarePacking.Finite.TileBounds

/-! # Counting centers close enough to require a wall shift -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Finite

def nearWall (t : ℝ) : ℝ := if t ≤ 71 / 100 then 1 else 0

theorem nearWall_nonneg (t : ℝ) : 0 ≤ nearWall t := by
  unfold nearWall
  split <;> norm_num

def wallCount (B : ℝ) (p : Point) : ℝ :=
  (nearWall p.1 + nearWall (B - p.1)) + (nearWall p.2 + nearWall (B - p.2))

private theorem tangent_sep {x x' t t' : ℝ} (hx : x ∈ Icc (1 / 2) (71 / 100))
    (hx' : x' ∈ Icc (1 / 2) (71 / 100)) (hs : 1 ≤ (x - x') ^ 2 + (t - t') ^ 2) :
    977 / 1000 < |t - t'| := by
  have h : |x - x'| ≤ 21 / 100 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 977 / 1000) (abs_nonneg _), sq_abs]
  have hb := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 21 / 100)).mpr h
  rw [sq_abs] at hb
  linarith

/-- Tangential bins of length 0.977 can each contain at most one such center. -/
private theorem one_wall {ι : Type*} [Fintype ι] {L d : ℝ} (hL : 16 ≤ L)
    (hd₀ : 0 ≤ d) (hd : d ≤ 1 / 1000)
    (x t : ι → ℝ) (hx : ∀ i, 1 / 2 ≤ x i)
    (ht : ∀ i, t i ∈ Icc (1 / 2) (L + d - 1 / 2))
    (hs : ∀ i j, i ≠ j → 1 ≤ (x i - x j) ^ 2 + (t i - t j) ^ 2) :
    ∑ i, nearWall (x i) ≤ 1025 / 1000 * L := by
  let S := Finset.univ.filter fun i => x i ≤ 71 / 100
  let bin := fun i => ⌊(t i - 1 / 2) * 1000 / 977⌋₊
  let n := ⌊(L + d - 1) * 1000 / 977⌋₊
  have hcard : S.card ≤ n + 1 := by
    rw [← Finset.card_range (n + 1)]
    apply Finset.card_le_card_of_injOn bin
    · intro i _
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(ht i).2]))
    · intro i hi j hj he
      by_contra hne
      have hsep := tangent_sep ⟨hx i, (Finset.mem_filter.mp hi).2⟩
        ⟨hx j, (Finset.mem_filter.mp hj).2⟩ (hs i j hne)
      have low (u : ι) : (bin u : ℝ) ≤ (t u - 1 / 2) * 1000 / 977 :=
        Nat.floor_le (by linarith [(ht u).1])
      have high (u : ι) : (t u - 1 / 2) * 1000 / 977 < (bin u : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have he' : (bin i : ℝ) = bin j := by rw [he]
      apply hsep.not_ge
      rw [abs_le]
      constructor <;> linarith [low i, low j, high i, high j]
  have h₀ : 0 ≤ L + d - 1 := by linarith
  have hn : (n : ℝ) ≤ (L + d - 1) * 1000 / 977 := Nat.floor_le (by positivity)
  calc
    _ = (S.card : ℝ) := by simp [S, nearWall]
    _ ≤ (n : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ _ := by linarith

theorem wallCount_sum {ι : Type*} [Fintype ι] {L d : ℝ} (hL : 16 ≤ L)
    (hd₀ : 0 ≤ d) (hd : d ≤ 1 / 1000) (P : Packing ι (L + d) (L + d)) :
    ∑ i, wallCount (L + d) (P.tile i).center ≤ 4 * (1025 / 1000 * L) := by
  let x := fun i => (P.tile i).center.1
  let y := fun i => (P.tile i).center.2
  have hx (i : ι) : x i ∈ Icc (1 / 2) (L + d - 1 / 2) := (center_range (P.contained i)).1
  have hy (i : ι) : y i ∈ Icc (1 / 2) (L + d - 1 / 2) := (center_range (P.contained i)).2
  have hs (i j : ι) (h : i ≠ j) : 1 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2 :=
    center_separation (P.disjoint h)
  simp only [wallCount, Finset.sum_add_distrib]
  rw [show ∀ t : ℝ, 4 * t = (t + t) + (t + t) by intro t; ring]
  refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
  · exact one_wall hL hd₀ hd x y (fun i => (hx i).1) hy hs
  · exact one_wall hL hd₀ hd (fun i => L + d - x i) y (fun i => by linarith [(hx i).2]) hy
      (fun i j h => by linarith [hs i j h])
  · exact one_wall hL hd₀ hd y x (fun i => (hy i).1) hx (fun i j h => by linarith [hs i j h])
  · exact one_wall hL hd₀ hd (fun i => L + d - y i) x (fun i => by linarith [(hy i).2]) hx
      (fun i j h => by linarith [hs i j h])

end SquarePacking.Finite
