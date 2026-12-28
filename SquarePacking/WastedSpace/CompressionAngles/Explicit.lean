module

public import SquarePacking.WastedSpace.CompressionAngles.Explicit.Count
public import SquarePacking.Finite.Goebel.Compression
public import SquarePacking.WastedSpace.Orientations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three orientations on every positive grid

The two strips and all four end blocks use the same two positive tangents.
Below the crossover the two-orientation square-root estimate suffices.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Explicit Staircase

private theorem root {k : ℕ} :
    ((k : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = k ∧
    ((k : ℝ) ^ (1 / 5 : ℝ)) ^ 2 = (k : ℝ) ^ (2 / 5 : ℝ) := by
  constructor <;> rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)] <;> norm_num

/-- Both positive slopes are shared by the two strips and the four ends. -/
theorem three_explicit_large {k : ℕ} (hk : 12 ^ 5 ≤ k) :
    let t := (k : ℝ) ^ (1 / 5 : ℝ)
    ∃ (L z p : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧
      0 < z ∧ z * t ^ 3 ≤ 3.001 ∧ 0 < p ∧ p * t ≤ 2.75 ∧
      (k : ℝ) ^ 2 - n ≤ 15.24 * t ^ 2 + 54 * t ∧
      ∀ i, (P.tile i).angle ∈ ({0, Real.arctan z, Real.arctan p} : Set ℝ) := by
  intro t
  have fifth : t ^ 5 = k := (root (k := k)).1
  have big : 12 ≤ t := by
    apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (by unfold t; positivity)
    rw [fifth]
    exact_mod_cast hk
  have tp : 0 < t := by linarith
  let b := ⌈2 / 3 * t ^ 3⌉₊
  let M := ⌈2 / 3 * t ^ 2⌉₊
  have bl : 2 / 3 * t ^ 3 ≤ b := Nat.le_ceil _
  have bu : (b : ℝ) ≤ 2 / 3 * t ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have ml : 2 / 3 * t ^ 2 ≤ M := Nat.le_ceil _
  have mu : (M : ℝ) ≤ 2 / 3 * t ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have t2 := pow_le_pow_left₀ (by norm_num) big 2
  have mu' : (M : ℝ) ≤ 0.674 * t ^ 2 := by linarith
  have m : 1 ≤ M := by exact_mod_cast (show 1 ≤ (M : ℝ) by linarith)
  have wide : b + 2 * M ≤ k := by
    suffices (b : ℝ) + 2 * M ≤ k by exact_mod_cast this
    linarith only [fifth, bu, mu, t2, mul_le_mul_of_nonneg_right big (sq_nonneg t),
      mul_le_mul_of_nonneg_right t2 (pow_nonneg tp.le 3)]
  obtain ⟨S, sb, rise, short, loss, bz, zl, zu, high, room⟩ := first big fifth bl bu ml mu'
  obtain ⟨T⟩ := Explicit.choose big zl zu ml mu'
  let A : Set ℝ := {0, Real.arctan S.z, Real.arctan T.p}
  have ends := end_fit T (A := A) (by simp [A]) (by simp [A]) big bl bu ml mu
    rise short loss bz high
  have mm : ((M - 1 : ℕ) : ℝ) = M - 1 := by rw [Nat.cast_sub m]; simp
  obtain ⟨L, lp, lt, fit⟩ := S.square (k := k) (m := M - 1) (A := A)
    (cost := 3.81 * t ^ 2 + 13.5 * t) (by simp [A]) (by simp [A]) (by omega)
    (by rwa [sb]) (by rwa [mm, sb]) (by rwa [mm, sb])
  obtain ⟨n, P, count, angles⟩ := fit.toPacking
  exact ⟨L, S.z, T.p, n, P, lp, lt, S.zp, zu, T.pp, T.pu, by linarith only [count], angles⟩

private theorem small {t k : ℝ} (lo : 1 ≤ t) (hi : t ≤ 12) (fifth : t ^ 5 = k) :
    4 * Real.sqrt (2 * k) + 2 ≤ 19.7 * t ^ 2 := by
  have sq := pow_le_pow_left₀ (by norm_num) lo 2
  rw [← fifth]
  rcases le_or_gt t 6 with h | h
  · have u : Real.sqrt (2 * t ^ 5) ≤ 4 * t ^ 2 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_right h (pow_nonneg
        (show 0 ≤ t by linarith) 4), pow_nonneg (show 0 ≤ t by linarith) 4]⟩
    linarith
  · have u : Real.sqrt (2 * t ^ 5) ≤ 4.9 * t ^ 2 := by
      apply Real.sqrt_le_iff.mpr
      have nn := pow_nonneg (show 0 ≤ t by linarith) 4
      exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_right hi nn]⟩
    nlinarith

/-- The sharper quadratic in the fifth root also holds below 12⁵. -/
theorem three_explicit {k : ℕ} (hk : 1 ≤ k) :
    ∃ (L : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧ P.UsesAtMost 3 ∧
      (k : ℝ) ^ 2 - n ≤ min (20 * (k : ℝ) ^ (2 / 5 : ℝ))
        (15.24 * (k : ℝ) ^ (2 / 5 : ℝ) + 54 * (k : ℝ) ^ (1 / 5 : ℝ)) := by
  classical
  let t := (k : ℝ) ^ (1 / 5 : ℝ)
  have tp : 0 ≤ t := by unfold t; positivity
  obtain ⟨fifth, sq⟩ := root (k := k)
  rw [← sq]
  suffices ∃ (L β α : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧
      (k : ℝ) ^ 2 - n ≤ min (20 * t ^ 2) (15.24 * t ^ 2 + 54 * t) ∧
      ∀ i, (P.tile i).angle ∈ ({0, β, α} : Set ℝ) by
    obtain ⟨L, β, α, n, P, lp, lt, loss, ang⟩ := this
    let S : Finset ℝ := {0, β, α}
    have size : S.card ≤ 3 := (Finset.card_insert_le ..).trans
      (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
    refine ⟨L, n, P, lp, lt,
      ⟨S.image orientation, Finset.card_image_le.trans size, fun i => ?_⟩, loss⟩
    exact Finset.mem_image_of_mem orientation (show (P.tile i).angle ∈ S by simpa [S] using ang i)
  rcases le_or_gt (12 ^ 5) k with large | early
  · obtain ⟨L, z, p, n, P, lp, lt, _, _, _, _, loss, ang⟩ := three_explicit_large large
    have big : 12 ≤ t := by
      apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) tp
      rw [fifth]
      exact_mod_cast large
    refine ⟨L, _, _, n, P, lp, lt, le_min (loss.trans ?_) loss, ang⟩
    change 15.24 * t ^ 2 + 54 * t ≤ 20 * t ^ 2
    nlinarith
  · obtain ⟨L, β, n, P, lp, lt, loss, ang⟩ := Goebel.Bands.compression_witness hk
    have lo : 1 ≤ t := by
      apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) tp
      rw [fifth, one_pow]
      exact_mod_cast hk
    have hi : t ≤ 12 := by
      apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (by norm_num)
      rw [fifth]
      exact_mod_cast early.le
    refine ⟨L, β, β, n, P, lp, lt, (loss.trans (small lo hi fifth)).trans ?_,
      fun i => by simpa using ang i⟩
    apply le_min <;> nlinarith

end SquarePacking.WastedSpace.CompressionAngles
