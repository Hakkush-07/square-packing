module

public import SquarePacking.Deficiency.OpenList
public import SquarePacking.Deficiency.Sampling.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From cap order to spatial order

A skipped level has value zero. Each positive running maximum occurs in
the spatial list, even when several levels used the same column. Only
the spatial list is charged for jumps.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Sampling

/-- The cap comparison uses only the running maxima z of the sampled
magnitudes. Here m = n - 1. No sorting of the sample or convergence of
changing envelopes is needed. The right side is the open-list numerator. -/
theorem mesh_records (m : ℕ) (v z : ℕ → ℝ) (start : z 0 = 0)
    (step : ∀ i < m, |v i| ≤ z (i + 1) ∧ |z i| ≤ z (i + 1) ∧
      z (i + 1) ≤ (i + 1 : ℝ) / (m + 1 : ℝ)) :
    (∑ i ∈ Finset.range m, v i ^ 2) / (m + 1 : ℝ) ≤
      ∑ i ∈ Finset.range m, (z (i + 1) ^ 2 - z i ^ 2) * (1 - z (i + 1)) := by
  let T (i : ℕ) := ((i : ℝ) - m) * z i ^ 2
  let gain (i : ℕ) := (z (i + 1) ^ 2 - z i ^ 2) * (1 - z (i + 1))
  have pm : 0 < (m + 1 : ℝ) := by positivity
  have one (i : ℕ) (hi : i ∈ Finset.range m) :
      v i ^ 2 ≤ gain i * (m + 1 : ℝ) + (T (i + 1) - T i) := by
    obtain ⟨mag, mono, cap⟩ := step i (Finset.mem_range.mp hi)
    have sq (x : ℝ) (h : |x| ≤ z (i + 1)) : x ^ 2 ≤ z (i + 1) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    have paid := mul_le_mul_of_nonneg_left ((le_div_iff₀ pm).mp cap)
      (sub_nonneg.mpr (sq _ mono))
    unfold T gain
    rw [Nat.cast_succ]
    linarith only [sq _ mag, paid]
  have total := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_range_sub, ← Finset.sum_mul,
    show T m = 0 by simp [T], show T 0 = 0 by simp [T, start], sub_zero, add_zero] at total
  exact (div_le_iff₀ pm).mpr total

def record (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => max (record v i) |v i|

private theorem record_mono (v : ℕ → ℝ) : Monotone (record v) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

theorem record_nonneg (v : ℕ → ℝ) (i : ℕ) : 0 ≤ record v i :=
  record_mono v (Nat.zero_le i)

variable {m : ℕ} {v : ℕ → ℝ} {p : List ℝ}

private theorem record_cap (cap : ∀ i < m, |v i| ≤ (i + 1 : ℝ) / (m + 1 : ℝ))
    (i : ℕ) (hi : i ≤ m) : record v i ≤ (i : ℝ) / (m + 1 : ℝ) := by
  induction i with
  | zero => simp [record]
  | succ i ih =>
    rw [record, Nat.cast_succ]
    exact max_le ((ih (Nat.le_of_succ_le hi)).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))) (cap i hi)

private theorem record_occurs (hit : ∀ i < m, v i ≠ 0 → v i ∈ p)
    (i : ℕ) (hi : i ≤ m) (h : record v i ≠ 0) : ∃ y ∈ p, |y| = record v i := by
  induction i with
  | zero => exact (h rfl).elim
  | succ i ih =>
    rw [record] at h ⊢
    rcases le_total |v i| (record v i) with e | e
    · rw [max_eq_left e] at h ⊢
      exact ih (Nat.le_of_succ_le hi) h
    · rw [max_eq_right e] at h ⊢
      exact ⟨_, hit i hi (fun hv => h (by rw [hv, abs_zero])), rfl⟩

private def history (v : ℕ → ℝ) (j : ℕ) := (List.range j).map (fun i => record v (i + 1))

private theorem record_area (cap : ∀ i < m, |v i| ≤ (i + 1 : ℝ) / (m + 1 : ℝ))
    (j : ℕ) (hj : j ≤ m) :
    OpenList.area (history v j) =
      ∑ i ∈ Finset.range j,
        (record v (i + 1) ^ 2 - record v i ^ 2) * (1 - record v (i + 1)) := by
  induction j with
  | zero => simp [history]
  | succ j ih =>
    have top : ∀ x ∈ history v j, |x| ≤ record v j := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      rw [abs_of_nonneg (record_nonneg v _)]
      exact record_mono v (List.mem_range.mp hi)
    have last : record v j = 0 ∨ record v j ∈ history v j := by
      cases j with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_self i), rfl⟩)
    have small : record v (j + 1) ≤ 1 := by
      refine (record_cap cap _ hj).trans ((div_le_one (by positivity : 0 < (m : ℝ) + 1)).mpr ?_)
      exact_mod_cast Nat.le_succ_of_le hj
    have snoc : history v (j + 1) = history v j ++ [record v (j + 1)] := by
      simp [history, List.range_succ]
    rw [snoc, OpenList.area_snoc (record_nonneg v j) (record_mono v (Nat.le_succ j)) top last,
      max_eq_left (sub_nonneg.mpr small), ih (Nat.le_of_succ_le hj), Finset.sum_range_succ]

/-- An arbitrary cap order is allowed. Repetitions need only one spatial
representative and a zero value needs none. -/
theorem mesh_area (cap : ∀ i < m, |v i| ≤ (i + 1 : ℝ) / (m + 1 : ℝ))
    (hit : ∀ i < m, v i ≠ 0 → v i ∈ p) :
    mean m (fun i => v i ^ 2) ≤ OpenList.area p := by
  have step (i : ℕ) (hi : i < m) :
      |v i| ≤ record v (i + 1) ∧ |record v i| ≤ record v (i + 1) ∧
        record v (i + 1) ≤ (i + 1 : ℝ) / (m + 1 : ℝ) := by
    rw [abs_of_nonneg (record_nonneg v i), ← Nat.cast_succ]
    exact ⟨le_max_right _ _, le_max_left _ _, record_cap cap _ hi⟩
  have h := mesh_records m v (record v) rfl step
  rw [← record_area cap m le_rfl] at h
  refine h.trans (OpenList.area_mono ?_)
  intro x hx hn
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [abs_of_nonneg (record_nonneg v _)]
  exact record_occurs hit _ (List.mem_range.mp hi) hn

end SquarePacking.Deficiency.Sampling
