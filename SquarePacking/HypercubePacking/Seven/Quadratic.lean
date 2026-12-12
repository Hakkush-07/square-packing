module

public import SquarePacking.HypercubePacking.Seven.Bounds
public import SquarePacking.HypercubePacking.Seven.Quadratic.Groups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The quadratic estimate on balanced columns

The diagonal of the kernel is zero. Splitting by sign turns its negative
quadratic form into twice the cross term minus the two within-group terms.
Summing over the orthogonal complement then eliminates the columns.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace SquarePacking.HypercubePacking.Seven

private def form (x y : Vec) : ℝ := ∑ i, ∑ k, kernel x i k * y i * y k

private theorem zero_mass {x y : Vec} (hx : ∀ i, 0 ≤ x i) (h : ∑ i, x i * |y i| = 0) :
    form x y = 0 := by
  have he (i) (hi : y i ≠ 0) : x i = 0 := by
    have hh := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun k _ => mul_nonneg (hx k) (abs_nonneg (y k)))).mp h i (mem_univ i)
    exact (mul_eq_zero.mp hh).resolve_right (abs_ne_zero.mpr hi)
  refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => ?_
  by_cases hi : y i = 0
  · simp [hi]
  by_cases hk : y k = 0
  · simp [hk]
  simp [kernel, he i hi, he k hk]

private theorem split_form (x y : Vec) (p : Axis → Prop) [DecidablePred p] :
    form x y =
      sameGroup (fun i : Subtype p => x i) (fun i => y i) +
      sameGroup (fun i : {k // ¬p k} => x i) (fun i => -y i) -
      2 * betweenGroups (fun i : Subtype p => x i) (fun i => y i)
        (fun i : {k // ¬p k} => x i) (fun i => -y i) := by
  let f (i k : Axis) := kernel x i k * y i * y k
  have symm (i k) : f i k = f k i := by
    simp only [f, kernel, eq_comm (a := i) (b := k), add_comm (x i ^ 2)]
    ring
  have neg (i : Subtype p) (k : {a // ¬p a}) : (i : Axis) ≠ k := fun e =>
    k.property (e ▸ i.property)
  have split (i) := Fintype.sum_subtype_add_sum_subtype p (f i)
  change ∑ i, ∑ k, f i k = _
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  simp_rw [← split, sum_add_distrib]
  rw [sum_comm (s := (univ : Finset {k // ¬p k})) (t := (univ : Finset (Subtype p)))]
  have rev (i : Subtype p) (k : {a // ¬p a}) : f k i = f i k := symm k i
  simp only [rev]
  simp only [sameGroup, betweenGroups, f, kernel, Subtype.val_inj, ite_eq_right (neg _ _),
    mul_neg, neg_mul, neg_neg, sum_neg_distrib]
  ring

private theorem balanced (test : AllocationTest) {x y : Vec} (hx : ∀ i, 0 ≤ x i)
    (hy : ∑ i, y i ^ 2 = 1) (hp : ∑ i, x i * y i = 0) :
    -form x y ≤ 1011 / 1000 * ∑ i, x i * |y i| := by
  let p (i : Axis) := 0 < y i
  let I := {i // p i}
  let J := {i // ¬p i}
  let b (i : I) := x i
  let c (j : J) := x j
  let u (i : I) := y i
  let v (j : J) := -y j
  have hu (i : I) : 0 ≤ u i := le_of_lt i.property
  have hv (j : J) : 0 ≤ v j := neg_nonneg.mpr (le_of_not_gt j.property)
  let A := ∑ i, b i * u i
  have ht : ∑ j, c j * v j = A := by
    have h := Fintype.sum_subtype_add_sum_subtype p (fun i => x i * y i)
    rw [hp] at h
    simp only [A, b, u, c, v, mul_neg, sum_neg_distrib]
    exact neg_eq_of_add_eq_zero_left h
  have mass : ∑ i, x i * |y i| = 2 * A := by
    rw [← Fintype.sum_subtype_add_sum_subtype p, two_mul, ← ht]
    have ep (i : I) : |y i| = u i := abs_of_nonneg (hu i)
    have en (j : J) : |y j| = v j := abs_of_nonpos (le_of_not_gt j.property)
    simp only [ep, en]
    rw [ht]
  rcases (show 0 ≤ A from sum_nonneg fun i _ => mul_nonneg (hx i) (hu i)).eq_or_lt with ha | ha
  · have h : ∑ i, x i * |y i| = 0 := by rw [mass, ← ha, mul_zero]
    rw [zero_mass hx h, h]
    simp
  have ne {α : Type} [Fintype α] {f : α → ℝ} (h : ∑ i, f i = A) :
      0 < Fintype.card α := by
    by_contra! he
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)
    rw [Fintype.sum_empty] at h
    exact ha.ne h
  have hi : 0 < Fintype.card I := ne (f := fun i => b i * u i) rfl
  have hj : 0 < Fintype.card J := ne ht
  have hcard : Fintype.card J = 7 - Fintype.card I := by
    simp [I, J, Axis]
  have hn : (∑ i, u i ^ 2) + ∑ j, v j ^ 2 = 1 := by
    simpa only [u, v, neg_sq] using
      (Fintype.sum_subtype_add_sum_subtype p (fun i => y i ^ 2)).trans hy
  have hs := sign_groups test ha b u c v (by omega) (by omega)
    (fun i => hx i) (fun j => hx j) hu hv rfl ht hn
  rw [mass, split_form x y p]
  change -(sameGroup b u + sameGroup c v - 2 * betweenGroups b u c v) ≤ _
  linarith only [hs]

/-- The quadratic test bounds the loss using only the allocation estimate. -/
theorem Complement.quadratic_le {x : Vec} (C : Complement x) (test : AllocationTest) :
    quadratic x ≤ 1011 / 1000 * C.loss := by
  calc
    _ = ∑ j ∈ C.cols, -form x (C.y j) := by
      simp only [form, ← sum_neg_distrib]
      rw [sum_comm (s := C.cols)]
      unfold quadratic
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_neg_distrib]
      simp_rw [mul_assoc, ← mul_sum, C.rows]
      by_cases h : i = k
      · simp [kernel, h]
      rw [ite_eq_right h]
      ring
    _ ≤ _ := by
      rw [Complement.loss, mul_sum]
      exact sum_le_sum fun j hj => balanced test C.nonneg (C.unit j hj) (C.perp j hj)

end SquarePacking.HypercubePacking.Seven
