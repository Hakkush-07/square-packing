module

public import SquarePacking.HypercubePacking.Seven.Simplex.Convex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two scalar expressions at the vertices of a simplex

The squared coordinates are p. Both expressions use unordered pairs, and
a mark in either order removes the corresponding product from Q.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace SquarePacking.HypercubePacking.Seven

def pairs : Finset (Axis × Axis) := univ.filter (fun a => a.1 < a.2)

def moment (p : Vec) := ∑ i ∈ univ.erase (0 : Axis), p i * √(p i)

def remainder (M : Finset (Axis × Axis)) (p : Vec) :=
  ∑ a ∈ pairs, if a ∈ M ∨ a.swap ∈ M then 0 else p a.1 * p a.2

def Q (M : Finset (Axis × Axis)) (p : Vec) :=
  2 - 2 * √(p 0) - (2 - √2) * (∑ i ∈ univ.erase (0 : Axis), √(p i)) +
    √(12 / 7) * (√(p 0) * √(1 - p 0)) - √2 * (alpha (p 0) * moment p) + remainder M p

def G (p : Vec) :=
  2 * (∑ a ∈ pairs, (p a.1 + p a.2) * pairRoot (p a.1) (p a.2)) -
    2 * (1011 / 1000) * ((∑ i, √(p i)) - 1)

private theorem pairs_sum (f : Axis → Axis → ℝ) (hs : ∀ i k, f i k = f k i) :
    (∑ i, ∑ k, if i = k then 0 else f i k) = 2 * ∑ a ∈ pairs, f a.1 a.2 := by
  rw [pairs, sum_filter, Fintype.sum_prod_type, two_mul]
  calc
    _ = ∑ i, ∑ k, ((if i < k then f i k else 0) + if k < i then f k i else 0) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy i k with h | h | h
      · simp [h.ne, h, h.not_gt]
      · simp [h]
      · simp [h.ne', h, h.not_gt, hs i k]
    _ = _ := by
      simp only [sum_add_distrib]
      exact congrArg (_ + ·) sum_comm

private theorem remainder_eq (x : Vec) (M : Finset (Axis × Axis)) :
    remainder M (fun i => x i ^ 2) = residual x M := by
  let f (i k : Axis) := if (i, k) ∈ M ∨ (k, i) ∈ M then 0 else x i ^ 2 * x k ^ 2
  have hs (i k : Axis) : f i k = f k i := by
    simp only [f, or_comm, mul_comm]
  rw [residual, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  change 2 * (∑ a ∈ pairs, f a.1 a.2) = _
  rw [← pairs_sum f hs]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  by_cases h : i = k <;> simp [h, f]

theorem Q_eq (x : Vec) (hx : ∀ i, 0 ≤ x i) (M : Finset (Axis × Axis)) :
    Q M (fun i => x i ^ 2) =
      √2 * traceBound x 0 + residual x M - 2 * ((∑ i, x i) - 1) := by
  have he : √(12 / 7) = √2 * √(6 / 7) := by
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [Q, remainder_eq x, he, traceBound, sum_sub_distrib, ← mul_sum,
    ← sum_erase_add univ x (mem_univ 0)]
  simp only [alpha, moment, sqrt_sq (hx _), pow_succ _ 2]
  ring

private theorem pair_value {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ 2 + b ^ 2) * pairRoot (a ^ 2) (b ^ 2) = √(a ^ 2 + b ^ 2) * a * b := by
  rw [pairRoot, sqrt_div (by positivity), sqrt_mul (sq_nonneg a), sqrt_sq ha, sqrt_sq hb]
  by_cases h : √(a ^ 2 + b ^ 2) = 0
  · simp [h]
  rw [← mul_div_assoc, div_eq_iff h]
  linear_combination -(a * b) * sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))

theorem G_eq (x : Vec) (hx : ∀ i, 0 ≤ x i) :
    G (fun i => x i ^ 2) = quadratic x - 2 * (1011 / 1000) * ((∑ i, x i) - 1) := by
  have hs (i k : Axis) :
      (x i ^ 2 + x k ^ 2) * pairRoot (x i ^ 2) (x k ^ 2) =
      (x k ^ 2 + x i ^ 2) * pairRoot (x k ^ 2) (x i ^ 2) := by
    rw [pairRoot, pairRoot, add_comm (x i ^ 2), mul_comm (x i ^ 2)]
  rw [G, ← pairs_sum _ hs]
  simp only [sqrt_sq (hx _)]
  refine congrArg (· - _) (sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_)
  rw [kernel]
  split
  · simp
  · exact pair_value (hx _) (hx _)

end SquarePacking.HypercubePacking.Seven
