module

public import SquarePacking.HypercubePacking.Seven.Quadratic.Defect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combining the positive and negative parts of a balanced column

The two groups have the same weighted mass. Scale the pair sums by this
mass, and use the defect inequality first across a row and then across rows.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace SquarePacking.HypercubePacking.Seven

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def sameGroup (b u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (if i = j then 0 else √(b i ^ 2 + b j ^ 2)) * u i * u j

def betweenGroups (b u : ι → ℝ) (c v : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, √(b i ^ 2 + c j ^ 2) * u i * v j

private theorem scaled_pair {A l m b c u v : ℝ} (ha : 0 ≤ A) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : A * l = b * u) (hm : A * m = c * v) :
    A * √(l ^ 2 * v ^ 2 + m ^ 2 * u ^ 2) = √(b ^ 2 + c ^ 2) * u * v := by
  have e : A ^ 2 * (l ^ 2 * v ^ 2 + m ^ 2 * u ^ 2) =
      (b ^ 2 + c ^ 2) * u ^ 2 * v ^ 2 := by
    rw [mul_add, ← mul_assoc, ← mul_pow, hl, ← mul_assoc, ← mul_pow A m, hm]
    ring
  have t := congrArg Real.sqrt e
  simpa only [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq ha,
    Real.sqrt_mul' _ (sq_nonneg v), Real.sqrt_mul' _ (sq_nonneg u),
    Real.sqrt_sq hu, Real.sqrt_sq hv] using t

private theorem same_eq {A : ℝ} (ha : 0 ≤ A) (b u l : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hl : ∀ i, A * l i = b i * u i) :
    sameGroup b u = 2 * (A * pairSum l u) := by
  unfold sameGroup pairSum
  rw [← mul_div_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  · simp
  · exact (scaled_pair ha (hu i) (hu j) (hl i) (hl j)).symm

omit [DecidableEq ι] [DecidableEq κ] in
private theorem across_eq {A : ℝ} (ha : 0 ≤ A) (b u l : ι → ℝ) (c v m : κ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hl : ∀ i, A * l i = b i * u i) (hm : ∀ j, A * m j = c j * v j) :
    betweenGroups b u c v = A * ∑ i, ∑ j, √(l i ^ 2 * v j ^ 2 + m j ^ 2 * u i ^ 2) := by
  rw [betweenGroups, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => (scaled_pair ha (hu i) (hv j) (hl i) (hm j)).symm

private theorem two_norms {s t : ℝ} (h : s ^ 2 + t ^ 2 = 1) :
    1 + 77 / 10000 * (s + t) ≤ 1011 / 1000 := by
  have ht : s + t ≤ 10 / 7 := by
    nlinarith only [h, sq_nonneg (s - t), sq_nonneg (s + t - 10 / 7)]
  linarith

private theorem normalized (test : AllocationTest)
    (l u : ι → ℝ) (m v : κ → ℝ) (hi : Fintype.card ι ≤ 6) (hk : Fintype.card κ ≤ 6)
    (hl : ∀ i, 0 ≤ l i) (hl₁ : ∑ i, l i = 1) (hm : ∀ i, 0 ≤ m i) (hm₁ : ∑ i, m i = 1)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hn : (∑ i, u i ^ 2) + ∑ j, v j ^ 2 = 1) :
    (∑ i, ∑ j, √(l i ^ 2 * v j ^ 2 + m j ^ 2 * u i ^ 2)) ≤
      1011 / 1000 + pairSum l u + pairSum m v := by
  let t := √(∑ j, v j ^ 2)
  have ht : t ^ 2 = ∑ j, v j ^ 2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hs : (√(∑ i, u i ^ 2)) ^ 2 + t ^ 2 = 1 := by
    rw [ht, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), hn]
  have first := sum_le_sum (s := univ) fun i _ => defect_scaled test m v hk hm hm₁ hv (hl i) (hu i)
  rw [sum_add_distrib, ← sum_mul, hl₁, one_mul] at first
  have second := defect test l u hi hl hl₁ hu (w := t) (sqrt_nonneg _)
  rw [ht, hn, sqrt_one] at second
  simp_rw [add_comm (_ * ∑ j, v j ^ 2) (_ ^ 2)] at first
  unfold t at *
  linarith only [first, second, two_norms hs]

omit [DecidableEq ι] in
private theorem weights {A : ℝ} (ha : 0 < A) (b u : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, b i * u i = A) :
    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i = 1) ∧ ∀ i, A * l i = b i * u i := by
  refine ⟨fun i => b i * u i / A, fun i => div_nonneg (mul_nonneg (hb i) (hu i)) ha.le, ?_, ?_⟩
  · rw [← sum_div, hs, div_self ha.ne']
  · exact fun i => mul_div_cancel₀ _ ha.ne'

theorem sign_groups (test : AllocationTest) {A : ℝ} (ha : 0 < A)
    (b u : ι → ℝ) (c v : κ → ℝ) (hi : Fintype.card ι ≤ 6) (hk : Fintype.card κ ≤ 6)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : ∑ i, b i * u i = A) (ht : ∑ j, c j * v j = A)
    (hn : (∑ i, u i ^ 2) + ∑ j, v j ^ 2 = 1) :
    2 * betweenGroups b u c v - sameGroup b u - sameGroup c v ≤ 2 * (1011 / 1000) * A := by
  obtain ⟨l, hl, hl₁, el⟩ := weights ha b u hb hu hs
  obtain ⟨m, hm, hm₁, em⟩ := weights ha c v hc hv ht
  rw [same_eq ha.le b u l hu el, same_eq ha.le c v m hv em,
    across_eq ha.le b u l c v m hu hv el em]
  have h := normalized test l u m v hi hk hl hl₁ hm hm₁ hu hv hn
  linarith only [mul_le_mul_of_nonneg_left h ha.le]

end SquarePacking.HypercubePacking.Seven
