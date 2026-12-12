module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pair allocation on at most six coordinates

The only external input is an upper envelope for a polynomial in two variables.
The row bound also holds for vectors with norm below one, and hence for a
restriction to any subset of the coordinates. This allows zero weights.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.Seven

def allocationPolynomial (t : ℝ) : ℝ :=
  (7071 + 2940 * t - 625 * t ^ 2 + 550 * t ^ 3 - 300 * t ^ 4) / 10000

/-- The same slope B must work simultaneously for every y in the unit interval. -/
def AllocationTest : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1,
    x + B * (1 - x ^ 2) + 5 * (y * (1 - allocationPolynomial (x - y)) - B * y ^ 2) ≤
      10077 / 10000

/-- The two allocations for an unordered pair lie in the unit disk. -/
theorem allocationPolynomial_sq {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    allocationPolynomial t ^ 2 + allocationPolynomial (-t) ^ 2 ≤ 1 := by
  have h : t ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left h (sq_nonneg (t ^ 2))
  have h₃ := mul_le_mul_of_nonneg_left h (sq_nonneg (t ^ 3))
  unfold allocationPolynomial
  linarith only [h₁, h₂, h₃, sq_nonneg t]

private theorem split_pair {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (a b : ℝ) :
    a * allocationPolynomial t + b * allocationPolynomial (-t) ≤
      Real.sqrt (a ^ 2 + b ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith only [sq_nonneg (a * allocationPolynomial (-t) - b * allocationPolynomial t),
    mul_le_mul_of_nonneg_left (allocationPolynomial_sq ht) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum over unordered pairs, written without imposing an order on the index type. -/
def pairSum (l u : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else Real.sqrt (l i ^ 2 * u j ^ 2 + l j ^ 2 * u i ^ 2)) / 2

private theorem row (test : AllocationTest) (hcard : Fintype.card ι ≤ 6)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i ^ 2 ≤ 1) (i : ι) :
    ∑ j, v j ≤ 10077 / 10000 +
      ∑ j ∈ univ.erase i, v j * allocationPolynomial (v i - v j) := by
  have unit (j : ι) : v j ∈ Set.Icc (0 : ℝ) 1 := by
    have h := single_le_sum (s := univ) (f := fun k => v k ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    exact ⟨hv j, by nlinarith only [h.trans hs, sq_nonneg (v j - 1)]⟩
  obtain ⟨B, hB, bound⟩ := test (v i) (unit i)
  let c := 10077 / 10000 - v i - B * (1 - v i ^ 2)
  have hc : 0 ≤ c := by
    have h := bound 0 ⟨le_rfl, zero_le_one⟩
    dsimp [c]
    linarith
  have count : (((univ.erase i).card : ℕ) : ℝ) ≤ 5 := by
    rw [card_erase_of_mem (mem_univ i), card_univ]
    exact_mod_cast (show Fintype.card ι - 1 ≤ 5 by omega)
  have hsum : (∑ j ∈ univ.erase i, (v j - v j * allocationPolynomial (v i - v j) -
      B * v j ^ 2)) ≤ c := by
    calc
      _ ≤ ∑ _j ∈ univ.erase i, c / 5 := by
        apply sum_le_sum
        intro j _
        dsimp [c]
        linarith only [bound (v j) (unit j)]
      _ ≤ c := by
        rw [sum_const, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right count hc]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum] at hsum
  have ht := sum_erase_add univ (fun j => v j ^ 2) (mem_univ i)
  have hsq : ∑ j ∈ univ.erase i, v j ^ 2 ≤ 1 - v i ^ 2 := by linarith
  dsimp [c] at hsum
  linarith only [hsum, mul_le_mul_of_nonneg_left hsq hB, sum_erase_add univ v (mem_univ i)]

/-- Within the selected coordinates, split a pair using the polynomial.
For a crossing pair, give the entire contribution to the row outside. -/
private def share (p : ι → Prop) [DecidablePred p] (u : ι → ℝ) (s : ℝ) (i j : ι) :=
  if i = j then 0 else if p j then
    if p i then u j * allocationPolynomial (u i / s - u j / s) else u j
  else 0

private theorem share_row (test : AllocationTest) (hcard : Fintype.card ι ≤ 6)
    (p : ι → Prop) [DecidablePred p] {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    {s : ℝ} (hs : 0 < s) (hn : ∑ j, u j ^ 2 ≤ s ^ 2) (i : ι) :
    (∑ j, if p j then u j else 0) ≤
      (if p i then 10077 / 10000 * s else 0) + ∑ j, share p u s i j := by
  by_cases hi : p i
  · let v := fun j => if p j then u j / s else 0
    have hv (j) : 0 ≤ v j := by
      unfold v
      split
      · exact div_nonneg (hu j) hs.le
      · exact le_rfl
    have hv1 : ∑ j, v j ^ 2 ≤ 1 := by
      calc
        _ ≤ ∑ j, (u j / s) ^ 2 := by
          apply sum_le_sum
          intro j _
          by_cases h : p j
          · simp [v, h]
          · simpa [v, h] using sq_nonneg (u j / s)
        _ ≤ 1 := by
          simp_rw [div_pow, ← sum_div]
          exact (div_le_one (by positivity : 0 < s ^ 2)).mpr hn
    have hrow := mul_le_mul_of_nonneg_left (row test hcard hv hv1 i) hs.le
    rw [mul_sum, mul_add, mul_sum] at hrow
    have scale (j) : s * v j = if p j then u j else 0 := by
      by_cases h : p j <;> simp [v, h, mul_div_cancel₀ _ hs.ne']
    simp_rw [scale] at hrow
    rw [ite_eq_left hi, ← sum_erase_add univ (share p u s i) (mem_univ i),
      show share p u s i i = 0 by simp [share], add_zero]
    apply hrow.trans
    apply add_le_add (mul_comm _ _).le
    apply sum_le_sum
    intro j hj
    have ne := (ne_of_mem_erase hj).symm
    rw [← mul_assoc, scale]
    by_cases h : p j <;> simp [share, ne, hi, h, v]
  · rw [ite_eq_right hi, zero_add]
    apply sum_le_sum
    intro j _
    by_cases h : i = j
    · subst j
      simp [share, hi]
    · simp [share, h, hi]

omit [Fintype ι] in
private theorem share_pair (p : ι → Prop) [DecidablePred p] (l u : ι → ℝ)
    {s : ℝ} (hu : ∀ i, u i / s ∈ Set.Icc (0 : ℝ) 1) (i j : ι) :
    l i * share p u s i j + l j * share p u s j i ≤
      if i = j then 0 else Real.sqrt (l i ^ 2 * u j ^ 2 + l j ^ 2 * u i ^ 2) := by
  by_cases ne : i = j
  · subst j
    simp [share]
  rw [ite_eq_right ne]
  by_cases hi : p i <;> by_cases hj : p j <;>
    simp only [share, ite_eq_right ne, ite_eq_right (Ne.symm ne), hi, hj, ↓reduceIte,
      mul_zero, add_zero, zero_add]
  · have ht : u i / s - u j / s ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith only [(hu i).1, (hu j).2], by linarith only [(hu j).1, (hu i).2]⟩
    simpa only [neg_sub, mul_pow, mul_assoc] using split_pair ht (l i * u j) (l j * u i)
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact le_add_of_nonneg_left (by positivity)
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact le_add_of_nonneg_right (by positivity)
  · exact Real.sqrt_nonneg _

/-- Allocate to an arbitrary subfamily without dividing by its probability mass.
Taking all indices gives the pair inequality. Selecting coordinates above their
share of the norm gives the defect estimate. -/
theorem allocation_on (test : AllocationTest) (l u : ι → ℝ)
    (hcard : Fintype.card ι ≤ 6) (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1)
    (hu : ∀ i, 0 ≤ u i) (p : ι → Prop) [DecidablePred p] :
    (∑ i, if p i then u i else 0) ≤
      10077 / 10000 * Real.sqrt (∑ i, u i ^ 2) * (∑ i, if p i then l i else 0) +
        pairSum l u := by
  let s := Real.sqrt (∑ i, u i ^ 2)
  have hsq : s ^ 2 = ∑ i, u i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have bound (i) : u i ≤ s := Real.le_sqrt_of_sq_le
    (single_le_sum (s := univ) (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
  rcases (show 0 ≤ s from Real.sqrt_nonneg _).eq_or_lt with hz | hs
  · have he (i) : u i = 0 := le_antisymm ((bound i).trans_eq hz.symm) (hu i)
    simp [he, pairSum]
  have unit (i) : u i / s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hu i) hs.le, (div_le_one hs).mpr (bound i)⟩
  let f := fun i j => l i * share p u s i j
  have budget : (∑ i, ∑ j, f i j) ≤ pairSum l u := by
    calc
      _ = (∑ i, ∑ j, (f i j + f j i)) / 2 := by
        simp_rw [sum_add_distrib]
        rw [show (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j from sum_comm]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (sum_le_sum fun i _ => sum_le_sum fun j _ => share_pair p l u unit i j) (by norm_num)
  calc
    _ = ∑ i, l i * (∑ j, if p j then u j else 0) := by rw [← sum_mul, hl1, one_mul]
    _ ≤ ∑ i, (10077 / 10000 * s * (if p i then l i else 0) + ∑ j, f i j) := by
      apply sum_le_sum
      intro i _
      have hr := mul_le_mul_of_nonneg_left (share_row test hcard p hu hs hsq.ge i) (hl i)
      rw [mul_add, mul_sum _ (share p u s i)] at hr
      apply hr.trans
      apply add_le_add _ le_rfl
      by_cases h : p i <;> simp [h, mul_comm]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add le_rfl budget

/-- The six-coordinate pair estimate, including the zero vector. -/
theorem allocation (test : AllocationTest) (l u : ι → ℝ)
    (hcard : Fintype.card ι ≤ 6) (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1)
    (hu : ∀ i, 0 ≤ u i) :
    (∑ i, u i) - 10077 / 10000 * Real.sqrt (∑ i, u i ^ 2) ≤ pairSum l u := by
  rw [sub_le_iff_le_add']
  simpa [hl1] using allocation_on test l u hcard hl hl1 hu (fun _ => True)

end SquarePacking.HypercubePacking.Seven
