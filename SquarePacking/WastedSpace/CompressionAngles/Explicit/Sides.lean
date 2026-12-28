module

public import SquarePacking.WastedSpace.CompressionAngles.Explicit.Floors
public import SquarePacking.WastedSpace.CompressionAngles.Explicit.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Packing and counting both side rows -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles.Explicit

open Staircase Set

namespace Block

variable (B : Block)

private def pair (i : ℕ) : ℝ := (⌊B.p * i⌋₊ : ℝ) + ⌊B.f + B.h * i⌋₊

private def edge (i : ℕ) : Set Point :=
  {x | x ∈ roof B.w B.r B.z ∧ B.M - (i : ℝ) - 1 < x.2 ∧ x.2 < B.M - (i : ℝ) ∧
    (x.1 < B.p * (B.M - x.2) ∨ B.w - B.f - B.h * (B.M - x.2) < x.1)}

private theorem fill {A : Set ℝ} (zero : 0 ∈ A) (tall : B.M - (3 : ℝ) ≤ B.r)
    {i : ℕ} (lo : 3 ≤ i) (hi : i < B.M) : Fits A (B.edge i) (B.pair i) := by
  let l := ⌊B.p * i⌋₊
  let u := ⌊B.f + B.h * i⌋₊
  let y := B.M - (i : ℝ) - 1
  have il : (3 : ℝ) ≤ i := by exact_mod_cast lo
  have ih : (i : ℝ) + 1 ≤ B.M := by exact_mod_cast hi
  have L : (l : ℝ) ≤ B.p * i := Nat.floor_le (mul_nonneg B.pp.le (Nat.cast_nonneg _))
  have U : (u : ℝ) ≤ B.f + B.h * i :=
    Nat.floor_le (add_nonneg B.fnn (mul_nonneg B.hp.le (Nat.cast_nonneg _)))
  have wide : B.p * i + (B.f + B.h * i) ≤ B.w := by
    have d : 0 < B.d := by rw [← B.spacing]; exact mul_pos (by positivity) B.ap
    linarith only [B.width, B.gap, mul_pos B.qp d, Nat.cast_nonneg (α := ℝ) B.P,
      mul_le_mul_of_nonneg_left (show (i : ℝ) ≤ B.M + 1 by linarith) (add_pos B.pp B.hp).le]
  have inside (x : Point) (a : 0 < x.1) (b : x.1 < B.w)
      (c : y < x.2) (d : x.2 < y + 1) : x ∈ roof B.w B.r B.z := by
    unfold y at c d
    exact ⟨a, b, by linarith, by linarith [mul_pos B.zp a]⟩
  let V := {x ∈ B.edge i | x.1 < B.p * i}
  let T := {x ∈ B.edge i | B.w - (B.f + B.h * i) < x.1}
  have left : Fits A V l := by
    refine ((Fits.grid zero l 1).move 0 y ?_).lower (by simp)
    rintro x ⟨a, b, c, d⟩
    rw [Nat.cast_one] at d
    have le : x.1 < B.p * i := b.trans_le L
    have top : y + x.2 < B.M - (i : ℝ) := by unfold y; linarith
    simp only [V, edge, mem_ofPred_eq, zero_add]
    refine ⟨⟨inside (x.1, y + x.2) a ?_ (by simp [c]) (by simpa using d),
      by unfold y; linarith, top, Or.inl ?_⟩, le⟩
    · simp only
      linarith [Nat.cast_nonneg (α := ℝ) u]
    · linarith [mul_lt_mul_of_pos_left top B.pp]
  have right : Fits A T u := by
    refine ((Fits.grid zero u 1).move (B.w - u) y ?_).lower (by simp)
    rintro x ⟨a, b, c, d⟩
    rw [Nat.cast_one] at d
    have le : B.w - (B.f + B.h * i) < B.w - u + x.1 := by linarith
    have top : y + x.2 < B.M - (i : ℝ) := by unfold y; linarith
    refine ⟨⟨inside (B.w - u + x.1, y + x.2) ?_ (by simp only; linarith) (by simp [c])
      (by simpa using d), ?_, top, Or.inr ?_⟩, le⟩
    · simp only
      linarith [Nat.cast_nonneg (α := ℝ) l]
    · simp only
      unfold y
      linarith
    · simp only
      linarith [mul_lt_mul_of_pos_left top B.hp]
  exact left.add right (fun _ h => h.1) (fun _ h => h.1)
    (fun _ a b => by linarith only [a.2, b.2, wide])

/-- Omit the top three rows. The left side loses nothing and the right
side loses at most two tiles. -/
theorem complete {A : Set ℝ} (zero : 0 ∈ A) (ang : B.α ∈ A) (size : 3 ≤ B.M)
    (tall : B.M - (3 : ℝ) ≤ B.r) (pl : 2 * B.p < 1) (hl : 2 * B.h < 1) :
    Fits A (roof B.w B.r B.z)
      (B.M * B.w - (B.p + B.h) * B.M ^ 2 / 2 -
        B.M * (1 + 2 * (B.p + B.h) + (B.d - 1)) - 1 / (8 * B.p) - 1 / (8 * B.h) - 2) := by
  let V := {x ∈ roof B.w B.r B.z | x ∉ B.middle}
  have sides : Fits A V (∑ i ∈ Finset.range (B.M - 3), B.pair (3 + i)) := by
    refine fit_sum _ (fun i => B.edge (3 + i)) _ (fun i h => B.fill zero tall (by omega)
      (by omega)) ?_ ?_
    · rintro i _ x ⟨a,_,_, e⟩
      refine ⟨a, fun m => ?_⟩
      rcases e with h | h
      · exact (not_lt_of_ge m.2.1.le) h
      · exact (not_lt_of_ge m.2.2.le) h
    · rintro i _ j _ lt x ⟨_, a,_,_⟩ ⟨_,_, b,_⟩
      linarith only [a, b, show ((3 + i : ℕ) : ℝ) + 1 ≤ (3 + j : ℕ) by exact_mod_cast
        (show 3 + i + 1 ≤ 3 + j by omega)]
  refine ((B.main zero ang).add sides (T := roof B.w B.r B.z) (fun _ h => h.1)
    (fun _ h => h.1) (fun _ h g => g.2 h)).lower ?_
  have tiny : ∑ i ∈ Finset.range 3, B.pair i ≤ 2 := by
    have e (x : ℝ) (u : x < 1) : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr u
    have r (x : ℝ) (u : x < 2) : (⌊x⌋₊ : ℝ) ≤ 1 := by
      have l : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by decide : 2 ≠ 0)).mpr (by simpa using u)
      exact_mod_cast Nat.le_of_lt_succ l
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pair, Nat.cast_zero, mul_zero,
      add_zero, Nat.floor_zero, e _ B.fl, Nat.cast_one, mul_one, Nat.cast_ofNat]
    rw [e B.p (by linarith), e (B.p * 2) (by linarith)]
    push_cast
    linarith only [r (B.f + B.h) (by linarith [B.fl]), r (B.f + B.h * 2) (by linarith [B.fl])]
  have total := Finset.sum_range_add B.pair 3 (B.M - 3)
  rw [Nat.add_sub_of_le size] at total
  have eq : ∑ i ∈ Finset.range B.M, B.pair i =
      (∑ i ∈ Finset.range B.M, (⌊0 + B.p * i⌋₊ : ℝ)) +
      ∑ i ∈ Finset.range B.M, (⌊B.f + B.h * i⌋₊ : ℝ) := by
    simp only [pair, Finset.sum_add_distrib, zero_add]
  linarith only [tiny, total, eq, floors 0 B.p B.pp B.M, floors B.f B.h B.hp B.M,
    congrArg (fun t => (B.M : ℝ) * t) B.width]

end Block

end SquarePacking.WastedSpace.CompressionAngles.Explicit
