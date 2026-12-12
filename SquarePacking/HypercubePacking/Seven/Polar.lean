module

public import SquarePacking.HypercubePacking.Seven.Frame
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Removing a large entry in the two-cube column estimate

After a sign change on the pivot row the block matrix is
`[a, -zᵀ; b, M]`. Its orthogonal reduction sends `z` to `b`.
Only the estimate on the sum of absolute values of `z` uses the dimension.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.Seven

variable {d : ℕ}

/-- Transfer the column estimates to any linear combination of the columns. -/
private theorem weighted {V : Fin d → Fin d → ℝ} {b z : Fin d → ℝ}
    (hw : ∀ i, width V i ≤ 2) (hs : ∀ j, score V j ≤ 1)
    (h : ∀ i, ∑ j, V i j * z j = b i) :
    ∑ i, |b i| * (2 - width V i) ≤ ∑ j, |z j| := by
  calc
    _ ≤ ∑ i, (∑ j, |V i j| * |z j|) * (2 - width V i) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hw i))
      rw [← h i]
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => V i j * z j) univ
    _ = ∑ j, score V j * |z j| := by
      simp only [score, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..
    _ ≤ _ := sum_le_sum fun j _ => mul_le_of_le_one_left (abs_nonneg _) (hs j)

/-- The rank-one correction preserves the width hypothesis. -/
private theorem reduction (M : Fin d → Fin d → ℝ) (b z : Fin d → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hz : ∑ j, z j ^ 2 = 1 - a ^ 2)
    (hm : ∀ i k, ∑ j, M i j * M k j = (if i = k then 1 else 0) - b i * b k)
    (hmz : ∀ i, ∑ j, M i j * z j = a * b i)
    (hw : ∀ i, |b i| + width M i ≤ 2) (hl : ∑ j, |z j| ≤ 1) :
    ∃ V : Fin d → Fin d → ℝ, Orthogonal V ∧ (∀ i, width V i ≤ 2) ∧
      (∀ i, ∑ j, V i j * z j = b i) ∧
      ∀ i, width V i ≤ width M i + |b i| * ((1 + a)⁻¹ * ∑ j, |z j|) := by
  let t := (1 + a)⁻¹
  have hp : 0 < 1 + a := by linarith
  have ht : t * (1 + a) = 1 := inv_mul_cancel₀ hp.ne'
  have ht' : t * (1 - a ^ 2) = 1 - a := by linear_combination (1 - a) * ht
  let V (i j : Fin d) := M i j + t * b i * z j
  have bound (i) : width V i ≤ width M i + |b i| * (t * ∑ j, |z j|) := by
    unfold width
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < t from inv_pos.mpr hp)]
    ring
  refine ⟨V, ?_, ?_, ?_, bound⟩
  · intro i k
    calc
      _ = (∑ j, M i j * M k j) + t * b k * (∑ j, M i j * z j) +
          t * b i * (∑ j, M k j * z j) + (t ^ 2 * b i * b k) * ∑ j, z j ^ 2 := by
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        unfold V
        ring
      _ = _ := by
        rw [hm, hmz, hmz, hz]
        linear_combination b i * b k * ht + t * b i * b k * ht'
  · have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    intro i
    have h := mul_le_of_le_one_right (abs_nonneg (b i))
      ((mul_le_of_le_one_right (inv_nonneg.mpr hp.le) hl).trans ht1)
    linarith only [bound i, h, hw i]
  · intro i
    calc
      _ = (∑ j, M i j * z j) + t * b i * ∑ j, z j ^ 2 := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        unfold V
        ring
      _ = b i := by rw [hmz, hz]; linear_combination b i * ht'

/-- Compare the original column score with that of the reduced block. -/
private theorem block (M : Fin d → Fin d → ℝ) (b z : Fin d → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hz : ∑ j, z j ^ 2 = 1 - a ^ 2) (hb : ∑ i, b i ^ 2 = 1 - a ^ 2)
    (hm : ∀ i k, ∑ j, M i j * M k j = (if i = k then 1 else 0) - b i * b k)
    (hmz : ∀ i, ∑ j, M i j * z j = a * b i)
    (hw : ∀ i, |b i| + width M i ≤ 2) (hl : ∑ j, |z j| ≤ 1)
    (ih : ∀ V : Fin d → Fin d → ℝ, Orthogonal V → (∀ i, width V i ≤ 2) →
      ∀ j, score V j ≤ 1) :
    a * (2 - (a + ∑ j, |z j|)) + ∑ i, |b i| * (2 - (|b i| + width M i)) ≤ 1 := by
  obtain ⟨V, hv, hwide, hvz, hr⟩ := reduction M b z a ha hz hm hmz hw hl
  let L := ∑ j, |z j|
  let t := (1 + a)⁻¹
  have ht : (1 - a ^ 2) * t = 1 - a := by
    have h : (1 + a) * t = 1 := mul_inv_cancel₀ (by linarith)
    linear_combination (1 - a) * h
  have ha1 : a ≤ 1 := by
    have he := sum_nonneg (s := univ) fun i _ => sq_nonneg (b i)
    nlinarith only [he, hb, sq_nonneg (a - 1)]
  calc
    _ ≤ a * (2 - (a + L)) + ((∑ i, |b i| * (2 - width V i)) +
        (∑ i, b i ^ 2) * (t * L - 1)) := by
      rw [sum_mul, ← sum_add_distrib]
      refine add_le_add le_rfl (sum_le_sum ?_)
      intro i _
      have h : width V i ≤ width M i + |b i| * (t * L) := hr i
      nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (b i)),
        congrArg (· * (t * L - 1)) (sq_abs (b i))]
    _ ≤ a * (2 - (a + L)) + (L + (1 - a ^ 2) * (t * L - 1)) := by
      rw [hb]
      exact add_le_add le_rfl (add_le_add (weighted hwide (ih V hv hwide) hvz) le_rfl)
    _ = 1 - 2 * ((1 - a) * (1 - L)) := by linear_combination L * ht
    _ ≤ 1 := sub_le_self _ (mul_nonneg (by norm_num)
      (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hl)))

/-- If a column has an entry of squared magnitude at least 5/6, deleting
its row and column reduces the estimate to one dimension lower. -/
theorem polar {U : Fin (d + 1) → Fin (d + 1) → ℝ}
    (hd : d + 1 ≤ 7) (hU : Orthogonal U) (hw : ∀ i, width U i ≤ 2)
    (ih : ∀ V : Fin d → Fin d → ℝ, Orthogonal V → (∀ i, width V i ≤ 2) →
      ∀ j, score V j ≤ 1) {i j : Fin (d + 1)} (h : 5 / 6 ≤ U i j ^ 2) :
    score U j ≤ 1 := by
  let a := |U i j|
  obtain ⟨e, he, he'⟩ : ∃ e : ℝ, |e| = 1 ∧ e * U i j = a := by
    rcases le_total 0 (U i j) with h | h
    · exact ⟨1, abs_one, by simp [a, abs_of_nonneg h]⟩
    · exact ⟨-1, by norm_num, by simp [a, abs_of_nonpos h]⟩
  let b (r : Fin d) := U (i.succAbove r) j
  let z (k : Fin d) := -(e * U i (j.succAbove k))
  let M (r k : Fin d) := U (i.succAbove r) (j.succAbove k)
  have hez (k) : |z k| = |U i (j.succAbove k)| := by simp [z, abs_mul, he]
  have hz : ∑ k, z k ^ 2 = 1 - a ^ 2 := by
    have hs := hU.row_sq i
    rw [Fin.sum_univ_succAbove _ j] at hs
    simp only [a, ← sq_abs (z _), hez, sq_abs]
    linarith only [hs]
  have hb : ∑ r, b r ^ 2 = 1 - a ^ 2 := by
    have hs := hU.col_sq j
    rw [Fin.sum_univ_succAbove _ i] at hs
    simp only [a, b, sq_abs]
    linarith only [hs]
  have hm (r s) : ∑ k, M r k * M s k = (if r = s then 1 else 0) - b r * b s := by
    have hr := hU (i.succAbove r) (i.succAbove s)
    simp only [Fin.sum_univ_succAbove _ j, Fin.succAbove_right_inj] at hr
    exact eq_sub_of_add_eq' hr
  have hmz (r) : ∑ k, M r k * z k = a * b r := by
    have hr := hU (i.succAbove r) i
    rw [Fin.sum_univ_succAbove _ j, ite_eq_right (i.succAbove_ne r)] at hr
    calc
      _ = -e * ∑ k, M r k * U i (j.succAbove k) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        unfold z
        ring
      _ = a * b r := by
        rw [← he']
        unfold M b
        linear_combination -e * hr
  have hw' (r) : |b r| + width M r ≤ 2 := by
    have hr := hw (i.succAbove r)
    rw [width, Fin.sum_univ_succAbove _ j] at hr
    exact hr
  have hl : ∑ k, |z k| ≤ 1 := by
    have hc := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k => |z k|)
    simp only [sq_abs, hz, card_univ, Fintype.card_fin, a] at hc
    have hd' : (d : ℝ) ≤ 6 := by exact_mod_cast (show d ≤ 6 by omega)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith only [hc, hd', mul_le_mul_of_nonneg_left h hd0,
      sq_nonneg ((∑ k, |z k|) - 1)]
  have H := block M b z a (abs_nonneg _) hz hb hm hmz hw' hl ih
  simp only [hez] at H
  rw [score, Fin.sum_univ_succAbove _ i]
  simp_rw [width, Fin.sum_univ_succAbove _ j]
  exact H

end SquarePacking.HypercubePacking.Seven
