module

public import SquarePacking.WastedSpace.SharpWaste.Charging.RowCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuation in both directions from one seed

Order the seed by transverse coordinate. The sign specifies
which of its tiles is lower. Reflecting the section reverses
both the index order and this sign.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y θ : ι → ℝ} {i j : ι} {u z t ρ σ B x : ℝ}

structure Seed (X Y : ι → ℝ) (i j : ι) (u z t ρ σ : ℝ) : Prop where
  sign : |σ| = 1
  first : u ≤ X i
  last : X j ≤ z
  midpoint : (Y i + Y j) / 2 = t
  off : X j - X i ∈ Icc ρ (1 - ρ)
  height : σ * (Y j - Y i) ∈ Icc (3 / 4) (5 / 4)

structure Persistence (X Y θ : ι → ℝ) (i j : ι) (u z t ρ σ B : ℝ) : Prop where
  right : ∃ n f, f 0 = i ∧ f 1 = j ∧ Run X Y θ f n z t (X j - X i) ρ σ B
  left : ∃ n f, f 0 = j ∧ f 1 = i ∧
    Run (fun k => -X k) Y θ f n (-u) t (X j - X i) ρ (-σ) B

theorem NearRow.reflect (h : NearRow (fun k => -X k) Y θ (-x) t B) :
    NearRow X Y θ x t B := by
  obtain ⟨k, hx, rest⟩ := h
  exact ⟨k, by rwa [neg_sub_neg, abs_sub_comm] at hx, rest⟩

theorem Persistence.cover (R : Persistence X Y θ i j u z t ρ σ B)
    (nn : ∀ i, 0 ≤ θ i) (inner : x ∈ Icc (u + 2) (z - 2)) :
    NearRow X Y θ x (t - σ / 2) B ∧ NearRow X Y θ x (t + σ / 2) B := by
  obtain ⟨n, f, fi, fj, right⟩ := R.right
  obtain ⟨m, g, gj, gi, left⟩ := R.left
  have stop : -x ≤ -u - 2 := by linarith [inner.1]
  have pos {α : ι → ℝ} {N : ℕ} {F : ℕ → ι} {a b c y : ℝ}
      (run : Run α Y θ F N a t b ρ c B) (start : α (F 1) ≤ y) (last : y ≤ a - 2) : 1 ≤ N := by
    by_contra! bad
    have eq : N = 0 := by omega
    have le := run.endPoint
    rw [eq] at le
    linarith [(run.forward 0 (Nat.zero_le _)).1]
  constructor
  · rcases le_total (X i) x with lo | hi
    · simpa using right.cover nn (Nat.zero_le n) (by rwa [fi]) inner.2
    have start : -X (g 1) ≤ -x := by rw [gi]; linarith
    exact NearRow.reflect (by simpa using left.cover nn (pos left start stop) start stop)
  rcases le_total (X j) x with lo | hi
  · have start : X (f 1) ≤ x := by rwa [fj]
    simpa [neg_div] using right.cover nn (pos right start inner.2) start inner.2
  apply NearRow.reflect
  have start : -X (g 0) ≤ -x := by rw [gj]; linarith
  simpa [neg_div] using left.cover nn (Nat.zero_le m) start stop

theorem Seed.persist (S : Seed X Y i j u z t ρ σ) {A : ℝ} {H G : ℝ → ℝ}
    (right : Paid X Y θ u z t ρ A H)
    (left : Paid (fun k => -X k) Y θ (-z) (-u) t ρ A G) :
    Persistence X Y θ i j u z t ρ σ (rowError A ρ) := by
  have mid : (Y j + Y i) / 2 = t := by rw [add_comm]; exact S.midpoint
  have lt : X i < X j := by linarith [S.off.1, right.cost.pos]
  have first : X i ∈ Icc u z := ⟨S.first, lt.le.trans S.last⟩
  have last : -X j ∈ Icc (-z) (-u) := ⟨by linarith [S.last], by linarith [S.first]⟩
  constructor
  · rw [← S.midpoint] at right ⊢
    exact right.start first S.sign S.off S.height
  rw [← mid] at left ⊢
  have off : -X i - -X j ∈ Icc ρ (1 - ρ) := by rw [neg_sub_neg]; exact S.off
  have height : -σ * (Y i - Y j) ∈ Icc (3 / 4) (5 / 4) := by
    rw [neg_mul, ← mul_neg, neg_sub]; exact S.height
  simpa only [neg_sub_neg] using left.start (i := j) (j := i) last
    ((abs_neg _).trans S.sign) off height

end SquarePacking.WastedSpace.SharpWaste.Charging
