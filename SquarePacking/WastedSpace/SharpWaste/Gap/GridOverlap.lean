module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TransportScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Overlap of padded steps on a fixed horizontal grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

namespace CoverGrid

private theorem limited_sum {I : Finset ℕ} {k : ℕ} {f : ℕ → ℝ} {C : ℝ}
    (nc : 0 ≤ C) (bound : ∀ i ∈ I, f i ≤ C)
    (close : ∀ i ∈ I, ∀ j ∈ I, f i ≠ 0 → f j ≠ 0 → j < i + k) :
    ∑ i ∈ I, f i ≤ k * C := by
  classical
  let J := I.filter fun i => f i ≠ 0
  have size : J.card ≤ k := by
    rcases J.eq_empty_or_nonempty with empty | pos
    · simp [empty]
    let i := J.min' pos
    obtain ⟨hi,pi⟩ := Finset.mem_filter.mp (J.min'_mem pos)
    have sub : J ⊆ Finset.Ico i (i + k) := by
      intro j hj
      obtain ⟨hj',pj⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_Ico.mpr ⟨J.min'_le _ hj,close _ hi _ hj' pi pj⟩
    simpa using Finset.card_le_card sub
  have same : ∑ i ∈ I, f i = ∑ i ∈ J, f i := by
    unfold J
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : f i = 0 <;> simp [e]
  rw [same]
  refine (Finset.sum_le_card_nsmul J f C (fun i hi =>
    bound _ (Finset.mem_filter.mp hi).1)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) nc

variable {u : ℕ → ℝ} {N k : ℕ} {D H : ℝ}

private theorem spread (ord : Monotone u)
    (step : ∀ i < N, D ≤ |u (i + 1) - u i|)
    {i j : ℕ} (ij : i ≤ j) (jn : j ≤ N) :
    (j : ℝ) * D - i * D ≤ u j - u i := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have inc := step j jn
    rw [abs_of_nonneg (sub_nonneg.mpr (ord (Nat.le_succ j)))] at inc
    push_cast
    linarith [ih (Nat.le_of_succ_le jn)]

private theorem near_steps (ord : Monotone u) (nd : 0 ≤ D)
    (step : ∀ i < N, D ≤ |u (i + 1) - u i|) (sep : 2 * H < k * D)
    {i j : ℕ} (jn : j < N) (same : u j - u (i + 1) ≤ 2 * H) :
    j < i + (k + 1) := by
  by_contra! far
  have ij : i + 1 + k ≤ j := by omega
  have large := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ij) nd
  push_cast at large
  have cost := spread ord step (show i + 1 ≤ j by omega) jn.le
  push_cast at cost
  linarith

def core (u : ℕ → ℝ) (H : ℝ) (i : ℕ) :=
  Icc (min (u i) (u (i + 1)) - H) (max (u i) (u (i + 1)) + H)

theorem vertical (ord : Monotone u ∨ Antitone u) (nd : 0 ≤ D)
    (step : ∀ i < N, D ≤ |u (i + 1) - u i|) (sep : 2 * H < k * D)
    {f : ℕ → ℝ} (z : ℝ) (cap : ∀ i < N, f i ≤ 1)
    (support : ∀ i < N, f i ≠ 0 → z ∈ core u H i) :
    ∑ i ∈ Finset.range N, f i ≤ ((k : ℝ) + 1) := by
  have price : (↑(k + 1 : ℕ) : ℝ) * 1 = k + 1 := by simp
  rw [← price]
  refine limited_sum zero_le_one (fun i hi => cap i (Finset.mem_range.mp hi)) ?_
  intro i hi j hj pi pj
  have left := (support j (Finset.mem_range.mp hj) pj).1
  have right := (support i (Finset.mem_range.mp hi) pi).2
  rcases ord with inc | dec
  · rw [min_eq_left (inc (Nat.le_succ j))] at left
    rw [max_eq_right (inc (Nat.le_succ i))] at right
    exact near_steps inc nd step sep (Finset.mem_range.mp hj) (by linarith)
  have bottom := (support i (Finset.mem_range.mp hi) pi).1
  have top := (support j (Finset.mem_range.mp hj) pj).2
  rw [min_eq_right (dec (Nat.le_succ i))] at bottom
  rw [max_eq_left (dec (Nat.le_succ j))] at top
  have neg : Monotone (fun i => -u i) := fun _ _ h => neg_le_neg (dec h)
  have step' : ∀ i < N, D ≤ |-u (i + 1) - -u i| := by
    intro n hn
    rw [neg_sub_neg,abs_sub_comm]
    exact step n hn
  exact near_steps neg nd step' sep (Finset.mem_range.mp hj) (by linarith)

theorem horizontal {I : Finset ℕ} {W C : ℝ} (pw : 0 < W) (nc : 0 ≤ C)
    {f : ℕ → ℝ} (x : ℝ) (cap : ∀ j ∈ I, f j ≤ C)
    (support : ∀ j ∈ I, f j ≠ 0 → x ∈ Icc (j * W - W) (j * W + 2 * W)) :
    ∑ j ∈ I, f j ≤ 4 * C := by
  apply le_trans (limited_sum (k := 4) nc cap ?_) (by norm_num)
  intro i hi j hj pi pj
  have left := (support j hj pj).1
  have right := (support i hi pi).2
  by_contra! far
  have low := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr far) pw.le
  push_cast at low
  linarith

end CoverGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
